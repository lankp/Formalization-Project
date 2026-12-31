/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.AbsolutelyQuasiSeparatedAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FaithfullyFlatPushforwardRetract
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DirectImageDevissage
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDevissage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.AffineDerivedPushforwardAcyclic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DirectImageInDerivedCategory
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.FppfDescent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.RelativeFinitePushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.StructureSheafComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQCoh
public import Preliminaries.Categories.Adjunction.CounitMatesComposition
public import Preliminaries.Categories.Adjunction.MateOfInvertibleCounit
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.CohomologyOnSites.DerivedTensor.UnitLeftIso
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplexGlobalNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison
public import Preliminaries.CohomologyOnSites.Perfect.DualityPairing
public import Preliminaries.DerivedCategories.HomFromSingleOfCycles
public import Preliminaries.DerivedCategories.HomotopyColimitCoprojections
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.OpenImmersions
public import SchemeTheory.MoreOnMorphisms.EtaleCoverFiniteLocallyFree

/-!
# Generation of `D_qc` by direct images from an étale covering

Let `w : W ⟶ Z` be an étale surjective morphism of quasi-compact quasi-separated algebraic spaces.
A thick subcategory of `D(𝒪_Z)` that contains `Rw_*M` for every `M ∈ D_qc(W)` contains `D_qc(Z)`.

## Main results

* `PushMem.of_retract`: if `𝒪_Y` is a direct summand of `Rg_*𝒪_T` for `g : T ⟶ Y`, and the direct
  image along `g ≫ m` sends `D_qc(T)` into a thick subcategory `P`, then the direct image along
  `m : Y ⟶ Z` sends `D_qc(Y)` into `P`.
* `PushMem.of_isEtale_of_isAffine`: if the direct image along an étale surjection `w : W ⟶ Z` sends
  `D_qc(W)` into a thick subcategory `P`, so does the direct image along every morphism to `Z` from
  an affine scheme.
* `prop_of_pushMem_of_isEtale`: in this case `P` contains `D_qc(Z)`.

## References

* [Stacks Project, Tag 02LH](https://stacks.math.columbia.edu/tag/02LH),
  [Tag 08GP](https://stacks.math.columbia.edu/tag/08GP),
  [Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)

## Tags

derived direct image, thick subcategory, projection formula, algebraic space
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y Z T : AlgebraicSpaces B S hS}

/-- If `𝒪_Y` is a direct summand of `Rg_*𝒪_T`, every `M ∈ D_qc(Y)` is a direct summand of `Rg_*N`
for some `N ∈ D_qc(T)`: by the projection formula (Stacks 08IN), `Rg_*𝒪_T ⊗^L M ≅ Rg_*(Lg^*M)`. -/
theorem exists_retract_push (g : T ⟶ Y) (hqc : IsQuasiCompact B S hS g.hom)
    (hqs : IsQuasiSeparated B S hS g.hom)
    (r : Retract (structureDerived Y) ((push g).obj (structureDerived T))) (M : D B S hS Y)
    (hM : Dqc Y M) :
    ∃ N : D B S hS T, Dqc T N ∧ Nonempty (Retract M ((push g).obj N)) := by
  have hO : Dqc T (structureDerived T) :=
    qcohDerived_singleFunctor_structureModule (X := T.1) (hX := T.2)
  let N : D B S hS T := tensorObj (structureDerived T) ((pull g).obj M)
  have := isIso_smallEtaleProjectionFormulaMap B S hS g hqc hqs (structureDerived T) hO M hM
  let e₁ : M ≅ tensorObj (structureDerived Y) M :=
    ((smallEtaleDerivedTensorProduct B S hS Y).unitLeftIso M).symm
  let e₂ : tensorObj ((push g).obj (structureDerived T)) M ≅ (push g).obj N :=
    asIso (smallEtaleProjectionFormulaMap B S hS g (structureDerived T) M)
  exact ⟨N, qcohDerived_smallEtaleDerivedTensor T _ _ hO
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS g M hM),
    ⟨((Retract.ofIso e₁).trans (r.map ((tensor Y).flip.obj M))).trans (Retract.ofIso e₂)⟩⟩

/-- **Descent along a morphism whose direct image splits off the structure sheaf**: let `g : T ⟶ Y`
be quasi-compact and quasi-separated with `𝒪_Y` a direct summand of `Rg_*𝒪_T`.  If the direct image
along `g ≫ m` sends `D_qc(T)` into `P`, closed under direct summands, then the direct image along
`m : Y ⟶ Z` sends `D_qc(Y)` into `P`. -/
theorem PushMem.of_retract
    {P : ObjectProperty (DerivedCategory (Space.Modules.{u, u} B S hS Z.1 Z.2))}
    [P.IsStableUnderRetracts] (g : T ⟶ Y)
    (hqc : IsQuasiCompact B S hS g.hom) (hqs : IsQuasiSeparated B S hS g.hom)
    (r : Retract (structureDerived Y) ((push g).obj (structureDerived T))) {m : Y ⟶ Z}
    (h : PushMem P (g ≫ m)) : PushMem P m := by
  intro M hM
  obtain ⟨N, hN, ⟨ρ⟩⟩ := exists_retract_push g hqc hqs r M hM
  let e : push (g ≫ m) ≅ push g ⋙ push m := (BaseChange.pullPseudofunctor B S hS).pushComp g m
  exact P.prop_of_retract ((ρ.map (push m)).trans (Retract.ofIso (e.app N).symm)) (h N hN)

/-- The open subspaces of a representable space given by an open covering of the scheme cover its
points. -/
theorem iUnion_range_pointsMap_representableOpenSubobject (T : BigFppfOver B S hS) {I : Type*}
    (O : I → ((BigFppfOver.toScheme B S hS).obj T).Opens) (hO : ⨆ i, O i = ⊤) :
    ⋃ i, Set.range (pointsMap B S hS _ (representableOpenSubobject B S hS T (O i)).ι) =
      Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  induction y using Quot.inductionOn with | _ p =>
  have hx : (BigFppfOver.toScheme B S hS).map p.value (IsLocalRing.closedPoint p.carrier) ∈
      ⨆ i, O i := hO ▸ trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  have hmem : p.value ∈ (representableOpenSubobject B S hS T (O i)).obj
      (Opposite.op p.siteObject) := by
    rw [mem_representableOpenSubobject_iff]
    rintro z ⟨a, rfl⟩
    have ha : a = IsLocalRing.closedPoint p.carrier :=
      (inferInstance : Subsingleton (PrimeSpectrum p.carrier)).elim _ _
    rwa [ha]
  let p' : FieldValuedPoint B S hS (representableOpenSubobject B S hS T (O i)).toFunctor :=
    { carrier := p.carrier, contained := p.contained, toBase := p.toBase, value := ⟨p.value, hmem⟩ }
  exact Set.mem_iUnion.2 ⟨i, p'.class, rfl⟩

/-- Let `w : W ⟶ Z` be étale and surjective, `W` quasi-compact and `Z` quasi-separated, and `y : U ⟶
Z` a morphism with `U` affine.  There is an étale surjective morphism `f : V ⟶ U` of affine schemes
which factors through the projection `U ×_Z W ⟶ U`. -/
private lemma exists_affine_etale_surjective_lift
    {W : AlgebraicSpaces B S hS} {w : W ⟶ Z} (hZqs : IsQuasiSeparatedSpace Z)
    (hWqc : IsQuasiCompactSpace B S hS W.1) (hét : IsEtale B S hS w.hom)
    (hsurj : IsSurjective B S hS w.hom) (U : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (y : (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS) ⟶ Z) :
    ∃ (V : BigFppfOver B S hS) (c : yoneda.obj V ⟶ (pullback y w).1) (f : V ⟶ U),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
      yoneda.map f = c ≫ (pullback.fst y w).hom ∧
      Etale ((BigFppfOver.toScheme B S hS).map f) ∧
      Surjective ((BigFppfOver.toScheme B S hS).map f) := by
  have : HasPullback y.hom w.hom := HasLimitsOfShape.has_limit _
  have := CategoryTheory.MorphismProperty.inverseImage_isStableUnderBaseChange
    (BigFppfOver.toScheme B S hS) (@Surjective.{u})
  have sq := IsPullback.of_hasPullback y w
  have hQqc : IsQuasiCompactSpace B S hS (pullback y w).1 :=
    isQuasiCompactSpace_of_iso B S hS (AlgebraicSpaces.isPullback_hom B S hS sq).isoPullback.symm
      (isQuasiCompactSpace_pullback B S hS y.hom w.hom
        (isAlgebraicSpace_yoneda B S hS U) Z.2
        (isQuasiCompactSpace_yoneda_of_isAffine B S hS U inferInstance) hWqc hZqs)
  obtain ⟨V, c, hV, hcs, hce⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS _ (pullback y w).2).1 hQqc
  let f : V ⟶ U := yoneda.preimage (c ≫ (pullback.fst y w).hom)
  have hf : yoneda.map f = c ≫ (pullback.fst y w).hom := yoneda.map_preimage _
  have hfét : Etale ((BigFppfOver.toScheme B S hS).map f) := by
    have h := isEtale_comp B S hS hce (isEtale_of_isPullback B S hS _ _ _ _ sq.flip hét)
    rw [← hf, isEtale_iff_presheaf_of_yoneda] at h
    exact (MorphismProperty.relative_map_iff (F := yoneda)
      (P := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))).1 h
  have hfs : Surjective ((BigFppfOver.toScheme B S hS).map f) := by
    have h := isSurjective_comp B S hS (isSurjective_of_presheafSurjective B S hS c hcs)
      (isSurjective_of_isPullback B S hS sq.flip hsurj)
    rw [← hf] at h
    exact (MorphismProperty.relative_map_iff (F := yoneda)
      (P := MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))).1
      ((surjective_yonedaMap_iff_surjective_pointsMap B S hS f).2 h)
  exact ⟨V, c, f, hV, hf, hfét, hfs⟩

section Etale

variable {P : ObjectProperty (DerivedCategory (Space.Modules.{u, u} B S hS Z.1 Z.2))}
  [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
  {W : AlgebraicSpaces B S hS} {w : W ⟶ Z}
  (hw : PushMem P w) (hZqs : IsQuasiSeparatedSpace Z)
  (hWqs : IsQuasiSeparatedSpace W)

include hw hWqs

/-- Let `W` be quasi-separated and `P` a triangulated subcategory.  Let `T` be an affine scheme with
a finite covering by quasi-compact opens `O i`, and `m : T ⟶ Z` a morphism whose restrictions to the
`O i` factor through `w : W ⟶ Z`.  If the direct image along `w` sends `D_qc(W)` into `P`, the
direct image along `m` sends `D_qc(T)` into `P`. -/
theorem PushMem.of_forall_opens_lift (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (m : (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ : AlgebraicSpaces B S hS) ⟶ Z)
    {I : Type*} [Finite I] [Nonempty I] (O : I → ((BigFppfOver.toScheme B S hS).obj T).Opens)
    (hO : ⨆ i, O i = ⊤) (hOc : ∀ i, CompactSpace (O i).toScheme)
    (hl : ∀ i, ∃ g : yoneda.obj (openSiteObject B S hS T (O i)) ⟶ W.1,
      g ≫ w.hom = yoneda.map (openSiteObjectHom B S hS T (O i)) ≫ m.hom) :
    PushMem P m := by
  have hTqs : IsAbsolutelyQuasiSeparated B S hS (yoneda.obj T) :=
    isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS T inferInstance
  have hOo (i) := representableOpenSubobject_isOpen B S hS T (O i)
  have hOqc (i) := representableOpenSubobject_isQuasiCompact B S hS T (O i) (hOc i)
  refine pushMem_of_forall_openPointsSubspace (T := ⟨_, isAlgebraicSpace_yoneda B S hS T⟩) hTqs m
    (fun i ↦ representableOpenSubobject B S hS T (O i)) hOo hOqc
    (iUnion_range_pointsMap_representableOpenSubobject T O hO) fun i ↦ ?_
  obtain ⟨g, hg⟩ := hl i
  let e := representableOpenSubobjectIso B S hS T (O i)
  have he : e.inv ≫ yoneda.map (openSiteObjectHom B S hS T (O i)) =
      (representableOpenSubobject B S hS T (O i)).ι :=
    (Iso.inv_comp_eq e).2 (Subfunctor.toRange_ι _).symm
  let k : (⟨_, (hOo i).1⟩ : AlgebraicSpaces B S hS) ⟶ W := ObjectProperty.homMk (e.inv ≫ g)
  have h := hw.comp k (isQuasiCompact_of_isQuasiCompactSpace B S hS W.2 hWqs
    (hOqc i) k.hom)
    (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS (hOo i).1
      (isAbsolutelyQuasiSeparated_of_isOpenSubspace B S hS hTqs _ (hOo i))
        k.hom)
  have hk : k ≫ w = ObjectProperty.homMk (representableOpenSubobject B S hS T (O i)).ι ≫ m :=
    ObjectProperty.hom_ext _ ((Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) hg).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.hom) he))))
  rwa [hk] at h

include hZqs

variable [P.IsStableUnderRetracts]

/-- **From an étale covering to an affine scheme**: let `w : W ⟶ Z` be étale and surjective, `W` and
`Z` quasi-separated and `W` quasi-compact.  If the direct image along `w` sends `D_qc(W)` into the
thick subcategory `P`, so does the direct image along every `y : U ⟶ Z` with `U` affine: an étale
covering of `U` by an affine scheme that lifts to `W` is refined by a finite locally free `T ⟶ U`
and a finite open covering of `T` ([Stacks, Tag 02LH]). -/
theorem PushMem.of_isEtale_of_isAffine (hWqc : IsQuasiCompactSpace B S hS W.1)
    (hét : IsEtale B S hS w.hom) (hsurj : IsSurjective B S hS w.hom) (U : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (y : (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS) ⟶ Z) :
    PushMem P y := by
  obtain ⟨V, c, f, _, hf, _, _⟩ :=
    exists_affine_etale_surjective_lift hZqs hWqc hét hsurj U y
  obtain ⟨T, _, p, I, _, _, O, hflat, hfp, hO, hOc, hl⟩ := exists_finiteLocallyFree_openCover_lift f
  obtain ⟨r⟩ := nonempty_retract_derivedModulePushforward_structureModule B S hS p hflat hfp
  have haff (X : BigFppfOver B S hS) (_ : IsAffine ((BigFppfOver.toScheme B S hS).obj X)) :
      IsAbsolutelyQuasiSeparated B S hS (yoneda.obj X) :=
    isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS X inferInstance
  refine PushMem.of_retract (representedSpaceMap B S hS p)
    (isQuasiCompact_of_isQuasiCompactSpace B S hS
      (isAlgebraicSpace_yoneda B S hS U)
      (haff U inferInstance) (isQuasiCompactSpace_yoneda_of_isAffine B S hS T inferInstance) _)
    (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS
      (isAlgebraicSpace_yoneda B S hS T) (haff T inferInstance) _) r
    (PushMem.of_forall_opens_lift hw hWqs T _ O hO hOc fun i ↦ ?_)
  obtain ⟨g, hg⟩ := hl i
  refine ⟨yoneda.map g ≫ c ≫ (pullback.snd y w).hom, ?_⟩
  have hsq : (pullback.fst y w).hom ≫ y.hom = (pullback.snd y w).hom ≫ w.hom :=
    congrArg (·.hom) (IsPullback.of_hasPullback y w).w
  have hg' : yoneda.map g ≫ c ≫ (pullback.fst y w).hom =
      yoneda.map (openSiteObjectHom B S hS T (O i)) ≫ yoneda.map p := by
    rw [← hf, ← yoneda.map_comp, hg, yoneda.map_comp]
  rw [Category.assoc, Category.assoc, ← hsq]
  exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm.trans
    ((congrArg (· ≫ y.hom) hg').trans (Category.assoc _ _ _))

/-- **Generation by an étale covering**: let `w : W ⟶ Z` be an étale surjective morphism of
quasi-compact quasi-separated algebraic spaces.  A thick subcategory `P` of `D(𝒪_Z)` that contains
`Rw_*M` for every `M ∈ D_qc(W)` contains `D_qc(Z)`. -/
theorem prop_of_pushMem_of_isEtale (hZqc : IsQuasiCompactSpace B S hS Z.1)
    (hWqc : IsQuasiCompactSpace B S hS W.1) (hét : IsEtale B S hS w.hom)
    (hsurj : IsSurjective B S hS w.hom) (E : D B S hS Z) (hE : Dqc Z E) : P E := by
  have h : PushMem P (𝟙 Z) := by
    refine pushMem_of_forall_isAffineSpace hZqc hZqs (𝟙 Z) fun Y y _ ⟨U, hU, ⟨e⟩⟩ ↦ ?_
    have : IsAffine ((BigFppfOver.toScheme B S hS).obj U) := hU
    let U' : AlgebraicSpaces B S hS := ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩
    let a : Y ⟶ U' := ObjectProperty.homMk e.hom
    let b : U' ⟶ Y := ObjectProperty.homMk e.inv
    have hab : a ≫ b = 𝟙 Y := ObjectProperty.hom_ext _ e.hom_inv_id
    have h := (PushMem.of_isEtale_of_isAffine hw hZqs hWqs hWqc hét hsurj U
      (b ≫ y ≫ 𝟙 Z)).comp_of_isIso a (inferInstanceAs (IsIso e.hom))
    rwa [← Category.assoc, hab, Category.id_comp] at h
  let i : push (𝟙 Z) ≅ 𝟭 _ := (BaseChange.pullPseudofunctor B S hS).pushId Z
  exact P.prop_of_iso (i.app E) (h E hE)

end Etale

end DCAG.AlgebraicSpace
