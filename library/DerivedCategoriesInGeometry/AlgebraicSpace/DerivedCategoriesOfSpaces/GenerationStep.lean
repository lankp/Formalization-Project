/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CompactGeneration/GenerationStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.CompactGeneration.SquareQcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineLift
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CompactLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ExcisionDerived
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.UnitLocus

/-!
# The induction step for compact generation of `D_QCoh`

Let `(U ⊆ W, j : V ⟶ W)` be an elementary distinguished square of algebraic spaces with `W`
quasi-separated, `U` quasi-compact and `V` affine.  If one compact object generates `D_QCoh(𝒪_U)`,
then one compact object generates `D_QCoh(𝒪_W)`.

## Main results

* `AlgebraicGeometry.Space.exists_isCompactObject_restrictOpen_iso_biprod_shift`: `G ⊕ G[1]`
  extends to a compact object, for `G` compact in `D_QCoh(𝒪_U)`.
* `AlgebraicGeometry.Space.exists_compact_generator_of_eds`: the induction step.

## References

* [Stacks Project, Tag 08EK](https://stacks.math.columbia.edu/tag/08EK)
* [Stacks Project, Tag 08HB](https://stacks.math.columbia.edu/tag/08HB)
* [Stacks Project, Tag 09IY](https://stacks.math.columbia.edu/tag/09IY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Pretriangulated

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

attribute [local instance] smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}

/-- Let `l` be a list of global functions on `V` such that each étale chart of `P = U ×_W V` is
covered by charts on which a member of `l` is a unit.  Then the Koszul object of `l` vanishes on
`P`. -/
theorem isZero_restrictSnd_koszul (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
    (l : List (DCAG.Cohomology.SiteModules.GlobalSectionRing
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS V hsq.isAlgebraicSpace).O))))
    (hb : ∀ U' : SmallEtale B S hS (edsInter B S hS hsq).1,
      unitLocusSieve B S hS hsq l U' ∈ SmallEtale.topology B S hS (edsInter B S hS hsq).1 U') :
    IsZero ((etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq)).mapDerivedCategory.obj (koszul hsq.isAlgebraicSpace l)) := by
  rw [DerivedCategory.isZero_iff_forall_isZero_homology]
  intro q
  refine IsZero.of_iso (isZero_of_forall_exists_sieve (edsInter B S hS hsq) _
    fun U' ↦ ⟨_, hb U', fun Y g hg ↦ ?_⟩)
    (((etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq)).mapDerivedCategoryHomologyIso q).app _)
  obtain ⟨a, ha, hu⟩ := hg
  exact subsingleton_homology_koszul_sections l _ ⟨a, ha, hu⟩ q

section Square

variable (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- The isomorphism `(Rj_{U*}A)|_V ≅ R(P ⟶ V)_*(A|_P)` for `A` in `D_QCoh(𝒪_U)`.  See
[Stacks, Tag 08GE]. -/
def qcohEdsBaseChangeIso (hUq : IsQuasiCompact B S hS (edsOpenHom B S hS hsq).hom)
    (hUs : IsQuasiSeparated B S hS (edsOpenHom B S hS hsq).hom)
    (hPq : IsQuasiCompact B S hS (edsSnd B S hS hsq).hom)
    (hPs : IsQuasiSeparated B S hS (edsSnd B S hS hsq).hom)
    (A : QuasicoherentDerivedCategory.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2) :
    (quasicoherentDerivedEtalePullback B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).obj
      ((quasicoherentDerivedPushforward B S hS (edsOpenHom B S hS hsq) hUq hUs).obj A) ≅
    (quasicoherentDerivedPushforward B S hS (edsSnd B S hS hsq) hPq hPs).obj
      ((quasicoherentDerivedEtalePullback B S hS (edsFst B S hS hsq)
        (isEtale_edsFst B S hS hsq)).obj A) :=
  (ObjectProperty.fullyFaithfulι _).preimageIso
    ((quasicoherentDerivedEtalePullbackCompιIso B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).app _ ≪≫
      (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.mapIso
        ((quasicoherentDerivedPushforwardCompιIso B S hS (edsOpenHom B S hS hsq) hUq hUs).app A) ≪≫
      (derivedPushforwardEtaleBaseChangeIso B S hS (isPullback_edsInter B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).app A.obj ≪≫
      (derivedModulePushforward B S hS (edsSnd B S hS hsq)).mapIso
        ((quasicoherentDerivedEtalePullbackCompιIso B S hS (edsFst B S hS hsq)
          (isEtale_edsFst B S hS hsq)).app A).symm ≪≫
      ((quasicoherentDerivedPushforwardCompιIso B S hS (edsSnd B S hS hsq) hPq hPs).app _).symm)

/-- On `D_QCoh`, restriction to `U` and then to `P` is restriction to `V` and then to `P`. -/
def qcohEdsRestrictInterIso :
    quasicoherentDerivedEtalePullback B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq) ⋙
      quasicoherentDerivedEtalePullback B S hS (edsFst B S hS hsq) (isEtale_edsFst B S hS hsq) ≅
    quasicoherentDerivedEtalePullback B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq) ⋙
      quasicoherentDerivedEtalePullback B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq) :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (quasicoherentDerivedEtalePullbackCompιIso B S hS
        (edsFst B S hS hsq) (isEtale_edsFst B S hS hsq)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (quasicoherentDerivedEtalePullbackCompιIso B S hS
        (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq)) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (edsDerivedRestrictInterIso B S hS hsq).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (quasicoherentDerivedEtalePullbackCompιIso B S hS
        (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (quasicoherentDerivedEtalePullbackCompιIso B S hS
        (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)).symm ≪≫
      (Functor.associator _ _ _).symm)

/-- An object of `D_QCoh(𝒪_W)` that restricts to zero on `U` and on `V` is zero. -/
theorem isZero_of_isZero_qcohRestrict_eds (N : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2)
    (hU : IsZero ((quasicoherentDerivedEtalePullback B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq)).obj N))
    (hV : IsZero ((quasicoherentDerivedEtalePullback B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).obj N)) : IsZero N :=
  IsZero.of_full_of_faithful_of_isZero (QcohDerived B S hS W).ι N
    (isZero_of_isZero_derivedRestrict_eds B S hS hsq N.obj
      (((QcohDerived B S hS _).ι.map_isZero hU).of_iso
        ((quasicoherentDerivedEtalePullbackCompιIso B S hS _ _).app N).symm)
      (((QcohDerived B S hS _).ι.map_isZero hV).of_iso
        ((quasicoherentDerivedEtalePullbackCompιIso B S hS _ _).app N).symm))

end Square

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with `V` affine, `U` quasi-compact
and `W` quasi-separated.  There is a finite list `l` of global functions on `V` such that an étale
chart of `V` on which one of them is a unit lies over `U ×_W V`, and such that the Koszul object of
`l` vanishes on `U ×_W V`. -/
private theorem exists_list_isZero_restrictSnd_koszul
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) (hVa : IsAffineSpace B S hS V)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1) :
    ∃ (l : List (DCAG.Cohomology.SiteModules.GlobalSectionRing
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
          (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2).O))))
      (T : SmallEtale B S hS (edsEtale B S hS hsq).1),
      Nonempty (IsTerminal T) ∧ IsAffineChart B S hS (edsEtale B S hS hsq).1 T ∧
      (∀ U : SmallEtale B S hS (edsEtale B S hS hsq).1, (∃ a ∈ l, IsUnit (a.1 (op U))) →
        ∃ U' : SmallEtale B S hS (edsInter B S hS hsq).1,
          Nonempty ((smallEtalePostcomp B S hS (edsSnd B S hS hsq)
            (isEtale_edsSnd B S hS hsq)).obj U' ≅ U)) ∧
      IsZero ((edsDerivedRestrictSnd B S hS hsq).obj (koszul (edsEtale B S hS hsq).2 l)) := by
  obtain ⟨l, ha, hb⟩ := exists_list_globalRing_unitLocus B S hS hsq hVa hUqc hWqs
  obtain ⟨T₀, hT₀, ⟨i⟩⟩ := hVa
  exact ⟨l, chartOfIso B S hS T₀ i, ⟨isTerminalChartOfIso (B := B) (S := S) (hS := hS) T₀ i⟩, hT₀,
    ha, isZero_restrictSnd_koszul hsq l hb⟩

/-- In an elementary distinguished square `(U ⊆ W, V ⟶ W)` with `V` affine, `U` quasi-compact and
`W` quasi-separated, the morphisms `U ⟶ W`, `V ⟶ W`, `U ×_W V ⟶ U` and `U ×_W V ⟶ V` are
quasi-compact and quasi-separated. -/
private theorem isQuasiCompact_and_isQuasiSeparated_eds
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) (hVa : IsAffineSpace B S hS V)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1) :
    (IsQuasiCompact B S hS (edsOpenHom B S hS hsq).hom ∧
      IsQuasiSeparated B S hS (edsOpenHom B S hS hsq).hom) ∧
    (IsQuasiCompact B S hS (edsEtaleHom B S hS hsq).hom ∧
      IsQuasiSeparated B S hS (edsEtaleHom B S hS hsq).hom) ∧
    (IsQuasiCompact B S hS (edsFst B S hS hsq).hom ∧
      IsQuasiSeparated B S hS (edsFst B S hS hsq).hom) ∧
    IsQuasiCompact B S hS (edsSnd B S hS hsq).hom ∧
      IsQuasiSeparated B S hS (edsSnd B S hS hsq).hom := by
  have hVqc : IsQuasiCompactSpace B S hS V := hVa.isQuasiCompactSpace
  have hVqs := IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hVa
  have hPqc := isQuasiCompactSpace_edsInter B S hS hsq hUqc hVqc hWqs
  exact ⟨⟨isQuasiCompact_edsOpenHom B S hS (hsq := hsq) hWqs hUqc,
      isQuasiSeparated_edsOpenHom B S hS hsq⟩,
    ⟨isQuasiCompact_edsEtaleHom B S hS (hsq := hsq) hWqs hVqc,
      isQuasiSeparated_edsEtaleHom B S hS (hsq := hsq) hVqs⟩,
    ⟨isQuasiCompact_edsFst B S hS (hsq := hsq) hWqs hPqc,
      isQuasiSeparated_edsFst B S hS (hsq := hsq) hVqs⟩,
    isQuasiCompact_edsSnd B S hS (hsq := hsq) hVqs hPqc, isQuasiSeparated_edsSnd B S hS hsq⟩

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square such that `U ×_W V ⟶ V` is
quasi-compact and quasi-separated.  An object of `D_QCoh(𝒪_W)` with compact restrictions to `U` and
to `V` is compact. -/
private theorem isCompactObject_of_isCompactObject_restrict_eds
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
    (hSq : IsQuasiCompact B S hS (edsSnd B S hS hsq).hom)
    (hSs : IsQuasiSeparated B S hS (edsSnd B S hS hsq).hom)
    (E : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2)
    (hU : IsCompactObject.{u} ((quasicoherentDerivedEtalePullback B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq)).obj E))
    (hV : IsCompactObject.{u} ((quasicoherentDerivedEtalePullback B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).obj E)) : IsCompactObject.{u} E := by
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS W.1 W.2
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS
    (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS
    (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS
    (edsInter B S hS hsq).1 (edsInter B S hS hsq).2
  refine isCompactObject_of_isQcohCompact_restrict_eds hsq E
    (isQcohCompact_of_isCompactObject B S hS _ _ hU)
    (isQcohCompact_of_isCompactObject B S hS _ _ hV) ?_
  exact (isQcohCompact_of_isCompactObject B S hS _ _
    (isCompactObject_quasicoherentDerivedEtalePullback_obj B S hS _ _ hSq hSs hV)).of_iso
      ((Dualizing.mapDerivedCategoryCompNatIso _ _ _ (edsFactorIsoEtale B S hS hsq)).app E.obj)

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with quasi-compact and
quasi-separated morphisms.  Objects of `D_QCoh(𝒪_U)` and `D_QCoh(𝒪_V)` with isomorphic restrictions
to `U ×_W V` are the restrictions of an object of `D_QCoh(𝒪_W)`. -/
private theorem exists_iso_restrict_eds (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
    (hUq : IsQuasiCompact B S hS (edsOpenHom B S hS hsq).hom)
    (hUs : IsQuasiSeparated B S hS (edsOpenHom B S hS hsq).hom)
    (hVq : IsQuasiCompact B S hS (edsEtaleHom B S hS hsq).hom)
    (hVs : IsQuasiSeparated B S hS (edsEtaleHom B S hS hsq).hom)
    (hSq : IsQuasiCompact B S hS (edsSnd B S hS hsq).hom)
    (hSs : IsQuasiSeparated B S hS (edsSnd B S hS hsq).hom)
    (A : QuasicoherentDerivedCategory.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2)
    (C : QuasicoherentDerivedCategory.{u, u} B S hS (edsEtale B S hS hsq).1
      (edsEtale B S hS hsq).2)
    (e : (quasicoherentDerivedEtalePullback B S hS (edsFst B S hS hsq)
        (isEtale_edsFst B S hS hsq)).obj A ≅
      (quasicoherentDerivedEtalePullback B S hS (edsSnd B S hS hsq)
        (isEtale_edsSnd B S hS hsq)).obj C) :
    ∃ E : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2,
      Nonempty ((quasicoherentDerivedEtalePullback B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq)).obj E ≅ A) ∧
      Nonempty ((quasicoherentDerivedEtalePullback B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).obj E ≅ C) :=
  exists_glue_of_excision
    (quasicoherentDerivedEtaleAdjunction B S hS _ (isEtale_edsOpenHom B S hS hsq) hUq hUs)
    (quasicoherentDerivedEtaleAdjunction B S hS _ (isEtale_edsEtaleHom B S hS hsq) hVq hVs)
    (quasicoherentDerivedEtaleAdjunction B S hS _ (isEtale_edsSnd B S hS hsq) hSq hSs)
    (qcohEdsBaseChangeIso hsq hUq hUs hSq hSs)
    (fun N hN ↦ IsZero.of_full_of_faithful_of_isZero (QcohDerived B S hS _).ι _
      (isZero_restrictOpen_derivedPushforwardEtale B S hS hsq N.obj
        ((QcohDerived B S hS _).ι.map_isZero hN)))
    (fun N hN ↦ isIso_quasicoherentDerivedEtaleAdjunction_counit_app B S hS _ _ hVq hVs N
      (isIso_etaleDerivedModuleAdjunction_counit_edsEtale B S hS hsq N.obj
        ((QcohDerived B S hS _).ι.map_isZero hN))) A C e

/-- Let `(U ⊆ W, j : V ⟶ W)` be an elementary distinguished square with `W` quasi-separated, `U`
quasi-compact and `V` affine.  Each compact object `G` of `D_QCoh(𝒪_U)` has a compact object `E` of
`D_QCoh(𝒪_W)` with `E|_U ≅ G ⊕ G[1]`. -/
theorem exists_isCompactObject_restrictOpen_iso_biprod_shift
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) (hVa : IsAffineSpace B S hS V)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    (G : QuasicoherentDerivedCategory.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2)
    (hGc : IsCompactObject.{u} G) :
    ∃ E : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2, IsCompactObject.{u} E ∧
      Nonempty ((quasicoherentDerivedEtalePullback B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq)).obj E ≅ G ⊞ G⟦(1 : ℤ)⟧) := by
  obtain ⟨⟨hUq, hUs⟩, ⟨hVq, hVs⟩, ⟨hFq, hFs⟩, hSq, hSs⟩ :=
    isQuasiCompact_and_isQuasiSeparated_eds hsq hVa hUqc hWqs
  obtain ⟨l, T, ⟨hT⟩, hTa, ha, hKP⟩ :=
    exists_list_isZero_restrictSnd_koszul hsq hVa hUqc hWqs
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS
    (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS
    (edsInter B S hS hsq).1 (edsInter B S hS hsq).2
  let bU := quasicoherentDerivedEtalePullback B S hS (edsFst B S hS hsq) (isEtale_edsFst B S hS hsq)
  -- the compact lift of `(G ⊕ G[1])|_P` to `V`
  obtain ⟨c, hc, ⟨ec⟩⟩ := exists_isCompactObject_restrict_iso_biprod_shift
    (X := edsEtale B S hS hsq) (Y := edsInter B S hS hsq) T hT hTa
    (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq) hSq hSs l ha hKP (bU.obj G)
    (isCompactObject_quasicoherentDerivedEtalePullback_obj B S hS _ _ hFq hFs hGc)
  have : bU.Additive := inferInstance
  have := preservesBinaryBiproducts_of_preservesBiproducts bU
  obtain ⟨E, ⟨eU⟩, ⟨eV⟩⟩ := exists_iso_restrict_eds hsq hUq hUs hVq hVs hSq hSs
    (G ⊞ G⟦(1 : ℤ)⟧) c (bU.mapBiprod G (G⟦(1 : ℤ)⟧) ≪≫
      biprod.mapIso (Iso.refl _) ((bU.commShiftIso (1 : ℤ)).app G) ≪≫ ec.symm)
  exact ⟨E, isCompactObject_of_isCompactObject_restrict_eds hsq hSq hSs E
    (isCompactObject_of_iso eU (isCompactObject_biprod hGc (isCompactObject_shift hGc 1)))
    (isCompactObject_of_iso eV hc), ⟨eU⟩⟩

/-- If every morphism from a shift of `Y` to `M` is zero, then so is every morphism from a shift of
a direct summand of `Y`. -/
private theorem eq_zero_of_retract_shift {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    {X Y M : C} (i : X ⟶ Y) (r : Y ⟶ X) (h : i ≫ r = 𝟙 X)
    (hY : ∀ (n : ℤ) (y : Y⟦n⟧ ⟶ M), y = 0) (n : ℤ) (x : X⟦n⟧ ⟶ M) : x = 0 := by
  rw [← Category.id_comp x, ← (shiftFunctor _ n).map_id, ← h, Functor.map_comp, Category.assoc,
    hY n (r⟦n⟧' ≫ x), comp_zero]

/-- If `G` is a weak generator of `D_QCoh(𝒪_X)` and every morphism from a shift of `G` to `A` is
zero, then `A` is zero. -/
private theorem isZero_of_isWeakTriangulatedGenerator {X : AlgebraicSpaces B S hS}
    {G : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2}
    (hG : (ObjectProperty.singleton G).IsWeakTriangulatedGenerator)
    (A : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (h : ∀ (n : ℤ) (x : G⟦n⟧ ⟶ A), x = 0) : IsZero A := by
  refine hG A fun X f hX ↦ ?_
  obtain ⟨Y, a, e, hY⟩ := hX
  rw [ObjectProperty.singleton_iff] at hY
  subst hY
  rw [← Category.id_comp f, ← e.hom_inv_id, Category.assoc, h a (e.inv ≫ f), comp_zero]

/-- Let the Koszul object `K` of a list of global functions on `V` vanish on `U ×_W V`.  Then `j_!K`
is a compact object of `D_QCoh(𝒪_W)`. -/
private theorem exists_isCompactObject_shriek_koszul
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
    (hVq : IsQuasiCompact B S hS (edsEtaleHom B S hS hsq).hom)
    (hVs : IsQuasiSeparated B S hS (edsEtaleHom B S hS hsq).hom)
    {T : SmallEtale B S hS (edsEtale B S hS hsq).1} (hT : IsTerminal T)
    (hTa : IsAffineChart B S hS (edsEtale B S hS hsq).1 T)
    (l : List (DCAG.Cohomology.SiteModules.GlobalSectionRing
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
        (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2).O))))
    (hKP : IsZero ((edsDerivedRestrictSnd B S hS hsq).obj (koszul (edsEtale B S hS hsq).2 l))) :
    ∃ h : QcohDerived B S hS W
      ((edsDerivedShriekEtale B S hS hsq).obj (koszul (edsEtale B S hS hsq).2 l)),
      IsCompactObject.{u} (⟨_, h⟩ : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2) := by
  have := isIso_derivedShriekToPushforwardEtale B S hS hsq _ hKP
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS W.1 W.2
  refine ⟨(QcohDerived B S hS W).prop_of_iso
    (asIso (derivedShriekToPushforwardEtale B S hS hsq _ hKP)).symm
    (qcohDerived_derivedModulePushforward_obj B S hS _ hVq hVs _ (qcohDerived_koszul l)), ?_⟩
  exact isCompactObject_of_isQcohCompact B S hS W _ (isQcohCompact_lowerShriek _ _
    (isQcohCompact_of_isCompactObject B S hS (edsEtale B S hS hsq)
      (koszulQuasicoherent (edsEtale B S hS hsq).2 l)
      (isCompactObject_koszulQuasicoherent _ hT hTa l)))

/-- Let `K` be an object of `D_QCoh(𝒪_V)` with `j_!K` in `D_QCoh(𝒪_W)`.  If every morphism from a
shift of `j_!K` to `M` is zero, then so is every morphism from a shift of `K` to `M|_V`. -/
private theorem hom_restrictEtale_eq_zero_of_shriek
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS (edsEtale B S hS hsq).1
      (edsEtale B S hS hsq).2)
    (h : QcohDerived B S hS W ((edsDerivedShriekEtale B S hS hsq).obj K.obj))
    (M : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2)
    (hM : ∀ (n : ℤ) (x : (⟨_, h⟩ : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2)⟦n⟧ ⟶ M),
      x = 0)
    (n : ℤ) (y : K⟦n⟧ ⟶ (quasicoherentDerivedEtalePullback B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).obj M) : y = 0 := by
  let ιV := (QcohDerived B S hS (edsEtale B S hS hsq)).ι
  let ιW := (QcohDerived B S hS W).ι
  let adjS := (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory
  let y₁ := (ιV.commShiftIso n).inv.app K ≫ ιV.map y
  let y₂ := (adjS.homEquiv ((ιV.obj K)⟦n⟧) M.obj).symm y₁
  let e : ιW.obj ((⟨_, h⟩ : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2)⟦n⟧) ≅
      (edsDerivedShriekEtale B S hS hsq).obj ((ιV.obj K)⟦n⟧) :=
    (ιW.commShiftIso n).app _ ≪≫
      (((edsDerivedShriekEtale B S hS hsq).commShiftIso n).app K.obj).symm
  have h₂ : y₂ = 0 := by
    have h₃ : ιW.map (ιW.preimage (e.hom ≫ y₂)) = 0 := by
      rw [hM n (ιW.preimage (e.hom ≫ y₂)), Functor.map_zero]
    rw [Functor.map_preimage] at h₃
    exact (cancel_epi e.hom).1 (h₃.trans comp_zero.symm)
  have h₁ : y₁ = 0 := by
    rw [← (adjS.homEquiv _ _).apply_symm_apply y₁]
    change adjS.homEquiv _ _ y₂ = 0
    rw [h₂, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  have h₀ : ιV.map y = 0 := (cancel_epi _).1 (h₁.trans comp_zero.symm)
  exact ιV.map_injective (h₀.trans (Functor.map_zero _ _ _).symm)

/-- Let `(U ⊆ W, j : V ⟶ W)` be an elementary distinguished square with `W` quasi-separated, `U`
quasi-compact and `V` affine.  If `D_QCoh(𝒪_U)` has a compact object that is a weak triangulated
generator, then so has `D_QCoh(𝒪_W)`. -/
theorem exists_compact_generator_of_eds
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) (hVa : IsAffineSpace B S hS V)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    (G : QuasicoherentDerivedCategory.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2)
    (hGc : IsCompactObject.{u} G) (hG : (ObjectProperty.singleton G).IsWeakTriangulatedGenerator) :
    ∃ E : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2,
      IsCompactObject.{u} E ∧ (ObjectProperty.singleton E).IsWeakTriangulatedGenerator := by
  obtain ⟨E₁, hE₁, ⟨eU⟩⟩ :=
    exists_isCompactObject_restrictOpen_iso_biprod_shift hsq hVa hUqc hWqs G hGc
  obtain ⟨⟨hUq, hUs⟩, ⟨hVq, hVs⟩, -, hSq, hSs⟩ :=
    isQuasiCompact_and_isQuasiSeparated_eds hsq hVa hUqc hWqs
  obtain ⟨l, T, ⟨hT⟩, hTa, ha, hKP⟩ :=
    exists_list_isZero_restrictSnd_koszul hsq hVa hUqc hWqs
  obtain ⟨hK'qc, hK'⟩ := exists_isCompactObject_shriek_koszul hsq hVq hVs hT hTa l hKP
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS W.1 W.2
  let K' : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2 := ⟨_, hK'qc⟩
  refine ⟨E₁ ⊞ K', isCompactObject_biprod hE₁ hK', fun M hM ↦ ?_⟩
  have hEn : ∀ (n : ℤ) (y : (E₁ ⊞ K')⟦n⟧ ⟶ M), y = 0 := fun n y ↦
    hM y ⟨E₁ ⊞ K', n, Iso.refl _, (ObjectProperty.singleton_iff _ _).2 rfl⟩
  exact isZero_of_orthogonal_glue
    (quasicoherentDerivedEtaleAdjunction B S hS _ (isEtale_edsOpenHom B S hS hsq) hUq hUs)
    (quasicoherentDerivedEtaleAdjunction B S hS _ (isEtale_edsSnd B S hS hsq) hSq hSs)
    (qcohEdsRestrictInterIso hsq) (qcohEdsBaseChangeIso hsq hUq hUs hSq hSs)
    (isZero_of_isZero_qcohRestrict_eds hsq) (koszulQuasicoherent (edsEtale B S hS hsq).2 l)
    (IsZero.of_full_of_faithful_of_isZero (QcohDerived B S hS _).ι _ hKP)
    (fun N hN horth ↦ isZero_of_hom_koszulQuasicoherent_shift_eq_zero_of_isZero_restrict
      (X := edsEtale B S hS hsq) _ hT hTa (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq) l ha N hN
      horth)
    G (isZero_of_isWeakTriangulatedGenerator hG) E₁ eU M
    (eq_zero_of_retract_shift biprod.inl biprod.fst biprod.inl_fst hEn)
    (hom_restrictEtale_eq_zero_of_shriek hsq (koszulQuasicoherent (edsEtale B S hS hsq).2 l) hK'qc M
      (eq_zero_of_retract_shift biprod.inr biprod.snd biprod.inr_snd hEn))

end AlgebraicGeometry.Space
