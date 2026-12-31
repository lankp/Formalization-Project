/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulSelfExtExteriorIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulQuotientStalk
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulSelfExtAugmentationFormula
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulSelfExtExteriorCriterion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulSelfExtStalkOverQuotient
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulSelfExtStalkPairing
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafUnitEvaluation
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CommutativeAlgebra.ExteriorPower.HomBaseChangeOnWedges
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDegreeZeroIso
public import Preliminaries.MoreOnAlgebra.ContractionDualOnABasis

/-!
# The self-Ext algebra of a Koszul quotient in degrees at most zero

Let `O♯` be a sheaf of commutative rings on a space, `φ : (O♯)ʳ ⟶ O♯` a morphism generating a sheaf
of ideals `𝓘`, `O_X = O♯/𝓘`, and `K` a Koszul complex resolving `O_X`. The sheaf
`Extⁱ_{O♯}(O_X, O_X)` vanishes for `i < 0`, and is `O_X` for `i = 0`. In negative degrees the
comparison `⋀ⁱ_{O_X}(Ext¹_{O♯}(O_X, O_X)) ⟶ Extⁱ_{O♯}(O_X, O_X)` ([Stacks, Tag 0BQY]) is therefore
an isomorphism.

## Main results

* `DCAG.RegularSequence.KoszulChainData.isZero_extSelfAlgebra_piece_of_neg`: the vanishing.
* `DCAG.RegularSequence.KoszulChainData.isIso_extComparison_of_neg`: the comparison in negative
  degrees.
* `DCAG.RegularSequence.KoszulChainData.homologyPieceZeroIsoQuotient`: the sheaf of degree zero,
  over `O♯`, is the quotient.
* `DCAG.RegularSequence.KoszulChainData.homIso_app_apply_homologyOne`: the unit of the self-Ext
  algebra corresponds to the augmentation.
* `DCAG.RegularSequence.KoszulChainData.homologyPieceZeroIsoQuotient_hom_val_app_homologyOne`: the
  identification in degree zero carries the unit of the algebra to the image of `1`.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry HomologicalComplex DCAG.ChainComplex

universe u

namespace DCAG.RegularSequence.KoszulChainData

open DCAG.Sites DCAG.SheafOfModules DCAG.RegularSequence

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (Opens.grothendieckTopology ↥X) CommRingCat.{u}]
  {r : ℕ}
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (koszulFreeSheaf Rc r)}
  {φ : koszulFreeSheaf Rc r ⟶
    SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Rc)}
  (K : KoszulChainData.{u, u, u} A φ) [QuasiIso K.augmentation]

/-- The self-Ext sheaf vanishes in negative degree. Its undescended form is the internal Hom
sheaf out of the degree-`i` term of the Koszul complex, which is zero for `i < 0`; descent leaves
the sections untouched, so the descended piece has only the zero section as well. -/
theorem isZero_extSelfAlgebra_piece_of_neg {i : ℤ} (hi : i < 0) :
    IsZero ((extSelfAlgebra Rc K).piece i) := by
  have hhom : IsZero (RingedSite.internalHomSheaf (ringedSite Rc) (K.chain.X i)
      (quotient Rc (φ := φ))) :=
    RingedSite.internalHomSheaf_isZero_of_isZero (ringedSite Rc) (K.isZero_chain_X_of_neg hi)
  have horig : IsZero ((homologyGradedAlgebra Rc (cochain Rc K)).piece i) :=
    IsZero.of_iso hhom (homIso Rc K i)
  rw [IsZero.iff_id_eq_zero]
  ext U y
  obtain ⟨z, rfl⟩ := (descendPieceAddEquiv Rc K i U).surjective y
  rw [section_eq_zero_of_isZero horig U z, map_zero, map_zero, map_zero]

/-- The comparison map `⋀ⁱ(Ext¹(O_X, O_X)) ⟶ Extⁱ(O_X, O_X)`, `extComparison`, is an isomorphism in
every negative degree. Both sides are zero objects there — the exterior algebra has no nonzero
negative piece, and the self-Ext sheaf vanishes by `isZero_extSelfAlgebra_piece_of_neg` — and a
morphism between zero objects is an isomorphism, the zero morphism being its inverse. -/
theorem isIso_extComparison_of_neg {i : ℤ} (hi : i < 0) : IsIso (extComparison Rc K i) := by
  have hsrc : IsZero ((extSelfExteriorAlgebra Rc K).exterior.piece i) :=
    isZero_exteriorPiece_of_neg (extSelfExteriorAlgebra Rc K) hi
  have htgt : IsZero ((extSelfAlgebra Rc K).piece i) :=
    isZero_extSelfAlgebra_piece_of_neg Rc K hi
  exact ⟨0, hsrc.eq_of_src _ _, htgt.eq_of_tgt _ _⟩

/-- The zeroth self-Ext sheaf, before descent, is the quotient itself. In degree zero the
Koszul complex is the structure sheaf, so the internal Hom sheaf out of it is its target:

`Ext⁰_{O♯}(O_X, O_X) ≅ SheafHom_{O♯}(K_0, O_X) ≅ SheafHom_{O♯}(O♯, O_X) ≅ O_X`. -/
def homologyPieceZeroIsoQuotient :
    (homologyGradedAlgebra Rc (cochain Rc K)).piece 0 ≅ quotient Rc (φ := φ) :=
  homIso Rc K 0 ≪≫
    DCAG.SheafOfModules.internalHomSheafIsoOfIsoUnit Rc (quotient Rc (φ := φ))
      K.chainXZeroIsoUnit

omit [HasWeakSheafify (Opens.grothendieckTopology ↥X) CommRingCat.{u}] in
/-- `DCAG.RegularSequence.KoszulChainData.homIso` carries the unit of the self-Ext algebra to the
augmentation `K_0 ⟶ O_X`. -/
theorem homIso_app_apply_homologyOne (U V : Opens ↥X) (i : V ⟶ U)
    (y : ((K.chain.X 0).over U).val.obj (op (Over.mk i))) :
    ((homIso Rc K 0).hom.val.app (op U)
          ((DCAG.SheafOfModules.homologyOne Rc (cochain Rc K)).val (op U))).app
        (op (Over.mk i)) y =
      eqToHom (congrArg
          (fun Z : StructureSheafModules Rc ↦ (Z.over U).val.obj (op (Over.mk i)))
          (show ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
              (quotient Rc (φ := φ))).X ((0 : ℤ) - 0) = quotient Rc (φ := φ) from
            by rw [sub_self]; rfl))
        (((augSingle Rc K).f ((0 : ℤ) - 0)).val.app (op V)
          (eqToHom (congrArg
            (fun Z : StructureSheafModules Rc ↦ (Z.over U).val.obj (op (Over.mk i)))
            (congrArg K.chain.X (neg_neg (0 : ℤ))).symm) y)) := by
  refine Eq.trans (homIso_app_apply Rc K 0 U V i
    ((DCAG.SheafOfModules.oneCycle Rc (cochain Rc K)).val.app (op U)
      (1 : (DCAG.SheafOfModules.Tensor.ringSheaf Rc).obj.obj (op U))) y) ?_
  refine congrArg _ (congrArg _ ?_)
  refine Eq.trans (congrArg
    (fun w ↦ RingedSite.applyHomSectionOver (ringedSite Rc)
      (RingedSite.sheafHomComplex (ringedSite Rc) (cochain Rc K) (cochain Rc K))
      U V i 0 (-(0 : ℤ)) ((0 : ℤ) - 0) (by ring) w
      (eqToHom (congrArg
        (fun Z : StructureSheafModules Rc ↦ (Z.over U).val.obj (op (Over.mk i)))
        (congrArg K.chain.X (neg_neg (0 : ℤ))).symm) y))
    (DCAG.SheafOfModules.iCycles_oneCycle Rc (cochain Rc K) (op U))) ?_
  exact RingedSite.applyHomSectionOver_idSection (ringedSite Rc) (cochain Rc K) U V i
    (-(0 : ℤ)) _

omit [HasWeakSheafify (Opens.grothendieckTopology ↥X) CommRingCat.{u}] in
/-- The zeroth identification carries the algebra unit to the image of `1` under the quotient
map. Composing `internalHomSheafIsoOfIsoUnit`, which evaluates a homomorphism at the image of
the unit section, with `homIso_app_apply_homologyOne`, which says the unit corresponds to the
augmentation: the augmentation precomposed with the trivialisation of the degree-zero term is the
quotient map, which is
`DCAG.RegularSequence.KoszulChainData.quotientPi` by its own definition. -/
theorem homologyPieceZeroIsoQuotient_hom_val_app_homologyOne (U : Opens ↥X) :
    (homologyPieceZeroIsoQuotient Rc K).hom.val.app (op U)
        ((DCAG.SheafOfModules.homologyOne Rc (cochain Rc K)).val (op U)) =
      eqToHom (congrArg
          (fun Z : StructureSheafModules Rc ↦ (Z.over U).val.obj (op (Over.mk (𝟙 U))))
          (show ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
              (quotient Rc (φ := φ))).X ((0 : ℤ) - 0) = quotient Rc (φ := φ) from
            by rw [sub_self]; rfl))
        ((quotientPi Rc K).val.app (op U)
          (1 : (structureSheaf Rc).obj.obj (op U))) := by
  refine Eq.trans (SheafOfModules.comp_val_app_apply _ _ (op U) _) ?_
  refine Eq.trans (DCAG.SheafOfModules.internalHomSheafIsoOfIsoUnit_hom_val_app Rc
    (quotient Rc (φ := φ)) K.chainXZeroIsoUnit U _) ?_
  refine Eq.trans (homIso_app_apply_homologyOne Rc K U U (𝟙 U) _) ?_
  refine congrArg _ ?_
  exact (SheafOfModules.comp_val_app_apply K.chainXZeroIsoUnit.inv ((augSingle Rc K).f 0) (op U)
    (1 : (structureSheaf Rc).obj.obj (op U))).symm

/-- The degree-zero identification, after restricting scalars. The composite of three
identifications already available: the descended piece restricts to the piece before descent
(`SheafOfModules.GradedAlgebra.restrictScalarsDescendPieceIso`), that piece is the quotient in
degree zero (`homologyPieceZeroIsoQuotient`), and the quotient — the cokernel of `φ` — is the
restriction of scalars of the unit of the quotient sheaf of rings
(`DCAG.Sites.cokernelIsoQuotientRingOfHom`). -/
def extSelfAlgebraPieceZeroIsoUnitRestricted :
    (SheafOfModules.restrictScalars (quotientRingHom (quotientIdeal Rc φ))).obj
        ((extSelfAlgebra Rc K).piece 0) ≅
      (SheafOfModules.restrictScalars (quotientRingHom (quotientIdeal Rc φ))).obj
        (SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X)
          (quotientStructureSheaf Rc φ))) :=
  haveI : Presheaf.IsLocallySurjective (Opens.grothendieckTopology ↥X)
      (quotientRingHom (quotientIdeal Rc φ)).hom :=
    isLocallySurjective_quotientRingHom_idealOfHom φ
  (SheafOfModules.GradedAlgebra.restrictScalarsDescendPieceIso
      (quotientRingHom (quotientIdeal Rc φ)) (homologyGradedAlgebra Rc (cochain Rc K))
      (smul_homologyPiece_eq_zero Rc K) 0 :
    (SheafOfModules.restrictScalars (quotientRingHom (quotientIdeal Rc φ))).obj
        ((extSelfAlgebra Rc K).piece 0) ≅
      (homologyGradedAlgebra Rc (cochain Rc K)).piece 0) ≪≫
    homologyPieceZeroIsoQuotient Rc K ≪≫ DCAG.Sites.cokernelIsoQuotientRingOfHom φ

/-- The zeroth piece of the self-Ext algebra is the unit of the quotient sheaf of rings.
Restriction of scalars along the quotient map is fully faithful, so the isomorphism of
`extSelfAlgebraPieceZeroIsoUnitRestricted` descends. -/
def extSelfAlgebraPieceZeroIsoUnit :
    (extSelfAlgebra Rc K).piece 0 ≅
      SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X)
        (quotientStructureSheaf Rc φ)) :=
  haveI : Presheaf.IsLocallySurjective (Opens.grothendieckTopology ↥X)
      (quotientRingHom (quotientIdeal Rc φ)).hom :=
    isLocallySurjective_quotientRingHom_idealOfHom φ
  (DCAG.SheafOfModules.ChangeOfRings.fullyFaithfulOfIsLocallySurjective
      (quotientRingHom (quotientIdeal Rc φ))).preimageIso
    (extSelfAlgebraPieceZeroIsoUnitRestricted Rc K)

/-- Equal morphisms of sheaves of modules agree on every local section. -/
private theorem val_app_apply_congr {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}} {M N : _root_.SheafOfModules.{u} R}
    {f g : M ⟶ N} (h : f = g) (V : Cᵒᵖ) (y : M.val.obj V) :
    f.val.app V y = g.val.app V y := by
  rw [h]

/-- The descended identification agrees with the restricted one on sections. Restriction of
scalars leaves the underlying presheaf of abelian groups untouched, so it is the identity on
sections; and the descended isomorphism is by construction the one whose image under restriction
of scalars is the restricted one, which is
`CategoryTheory.Functor.FullyFaithful.map_preimage`. -/
theorem extSelfAlgebraPieceZeroIsoUnit_hom_val_app (U : (Opens ↥X)ᵒᵖ)
    (x : ((extSelfAlgebra Rc K).piece 0).val.obj U) :
    (extSelfAlgebraPieceZeroIsoUnit Rc K).hom.val.app U x =
      (extSelfAlgebraPieceZeroIsoUnitRestricted Rc K).hom.val.app U x := by
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology ↥X)
      (quotientRingHom (quotientIdeal Rc φ)).hom :=
    isLocallySurjective_quotientRingHom_idealOfHom φ
  exact val_app_apply_congr
    ((DCAG.SheafOfModules.ChangeOfRings.fullyFaithfulOfIsLocallySurjective
      (quotientRingHom (quotientIdeal Rc φ))).map_preimage
      (extSelfAlgebraPieceZeroIsoUnitRestricted Rc K).hom) U x

omit [HasWeakSheafify (Opens.grothendieckTopology ↥X) CommRingCat.{u}]
  [QuasiIso K.augmentation] in
/-- The three degree-zero transports compose to the identity. The identification of the
degree-zero term of a chain complex concentrated in degree zero, the comparison of the two readings
of such a complex, and the transport that `homIso` carries in degree zero, all sit between objects
that are the quotient, and their composite is the identity. -/
theorem singleObjXSelf_inv_comp_quotientSingleIso_comp_eqToHom :
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0
          (koszulQuotient.{u, u, u} φ)).inv ≫
        ((quotientSingleIso Rc (φ := φ)).hom).f 0 ≫
        eqToHom (show ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
            (quotient Rc (φ := φ))).X ((0 : ℤ) - 0) = quotient Rc (φ := φ) from
          by rw [sub_self]; rfl) =
      𝟙 (quotient Rc (φ := φ)) := by
  refine SheafOfModules.hom_ext ?_
  refine PresheafOfModules.hom_ext ?_
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

omit [HasWeakSheafify (Opens.grothendieckTopology ↥X) CommRingCat.{u}]
  [QuasiIso K.augmentation] in
/-- The quotient map read into the degree-zero term of the single complex, transported back, is
the quotient map. The two transports that `quotientPi` carries cancel against the one `homIso`
carries, by `singleObjXSelf_inv_comp_quotientSingleIso_comp_eqToHom`, and the trivialisation of the
degree-zero Koszul term cancels against its inverse. -/
theorem quotientPi_comp_eqToHom :
    quotientPi Rc K ≫
        eqToHom (show ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
            (quotient Rc (φ := φ))).X ((0 : ℤ) - 0) = quotient Rc (φ := φ) from
          by rw [sub_self]; rfl) =
      koszulQuotientπ.{u, u, u} φ := by
  have hT : ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
      (quotient Rc (φ := φ))).X ((0 : ℤ) - 0) = quotient Rc (φ := φ) := by
    rw [sub_self]; rfl
  have h0 : (augSingle Rc K).f 0 = K.chainXZeroIsoUnit.hom ≫ koszulQuotientπ.{u, u, u} φ ≫
      ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0
          (koszulQuotient.{u, u, u} φ)).inv ≫ ((quotientSingleIso Rc (φ := φ)).hom).f 0) := by
    rw [show (augSingle Rc K).f 0 = K.augmentation.f 0 ≫
        ((quotientSingleIso Rc (φ := φ)).hom).f 0 from rfl, K.augmentation_f_zero,
      show K.augmentationZero = K.chainXZeroIsoUnit.hom ≫ koszulQuotientπ.{u, u, u} φ from rfl]
    exact Category.assoc _ _ _
  have hτ := singleObjXSelf_inv_comp_quotientSingleIso_comp_eqToHom Rc (φ := φ)
  refine SheafOfModules.hom_ext ?_
  refine PresheafOfModules.hom_ext ?_
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  refine Eq.trans (congrArg (fun t ↦ (eqToHom hT).val.app U t)
    (val_app_apply_congr h0 U (K.chainXZeroIsoUnit.inv.val.app U c))) ?_
  refine Eq.trans (val_app_apply_congr hτ U
    ((koszulQuotientπ.{u, u, u} φ).val.app U
      (K.chainXZeroIsoUnit.hom.val.app U (K.chainXZeroIsoUnit.inv.val.app U c)))) ?_
  exact congrArg (fun t ↦ (koszulQuotientπ.{u, u, u} φ).val.app U t)
    (val_app_apply_congr K.chainXZeroIsoUnit.inv_hom_id U c)

/-- The degree-zero identification carries the algebra unit to `1`. This is the hypothesis
`SheafOfModules.GradedAlgebra.isIso_unitalHom_app_zero` uses for the target of the comparison.
-/
theorem extSelfAlgebraPieceZeroIsoUnit_hom_val_app_one (U : Opens ↥X) :
    (extSelfAlgebraPieceZeroIsoUnit Rc K).hom.val.app (op U)
        ((extSelfAlgebra Rc K).one.eval (op U)) =
      (1 : (toRingCat (Opens.grothendieckTopology ↥X)
        (quotientStructureSheaf Rc φ)).obj.obj (op U)) := by
  have hT : ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
      (quotient Rc (φ := φ))).X ((0 : ℤ) - 0) = quotient Rc (φ := φ) := by
    rw [sub_self]; rfl
  refine Eq.trans (extSelfAlgebraPieceZeroIsoUnit_hom_val_app Rc K (op U) _) ?_
  refine Eq.trans (SheafOfModules.comp_val_app_apply _ _ (op U) _) ?_
  refine Eq.trans (SheafOfModules.comp_val_app_apply _ _ (op U) _) ?_
  refine Eq.trans (congrArg (fun z ↦ (DCAG.Sites.cokernelIsoQuotientRingOfHom
    φ).hom.val.app (op U) z)
    (homologyPieceZeroIsoQuotient_hom_val_app_homologyOne Rc K U)) ?_
  refine Eq.trans (congrArg (fun z ↦ (DCAG.Sites.cokernelIsoQuotientRingOfHom
    φ).hom.val.app (op U) z)
    ((DCAG.SheafOfModules.eqToHom_over_val_app Rc hT U (op (Over.mk (𝟙 U))) _).symm.trans
      (DCAG.SheafOfModules.over_val_app_id Rc (eqToHom hT) U _))) ?_
  refine Eq.trans (congrArg (fun z ↦ (DCAG.Sites.cokernelIsoQuotientRingOfHom
    φ).hom.val.app (op U) z)
    ((SheafOfModules.comp_val_app_apply (quotientPi Rc K) (eqToHom hT) (op U)
      (1 : (structureSheaf Rc).obj.obj (op U))).symm.trans
      (val_app_apply_congr (quotientPi_comp_eqToHom Rc K) (op U) _))) ?_
  refine Eq.trans ((SheafOfModules.comp_val_app_apply (koszulQuotientπ.{u, u, u} φ)
    (DCAG.Sites.cokernelIsoQuotientRingOfHom φ).hom (op U)
    (1 : (structureSheaf Rc).obj.obj (op U))).symm.trans
    (val_app_apply_congr (DCAG.Sites.cokernelπ_comp_cokernelIsoQuotientRingOfHom φ)
      (op U) _)) ?_
  exact map_one ((quotientRingHom (quotientIdeal Rc φ)).hom.app (op U)).hom

/-- The comparison map `⋀ⁱ(Ext¹(O_X, O_X)) ⟶ Extⁱ(O_X, O_X)`, `extComparison`, is an isomorphism in
degree zero. Both graded algebras have their zeroth piece free of rank one on the unit — the
exterior algebra by construction
(`SheafOfModules.TensorExteriorSymmetricAlgebras.exteriorPieceZeroIsoUnit`), the self-Ext algebra
because `Ext⁰` is the quotient, generated by the identity class (`extSelfAlgebraPieceZeroIsoUnit`) —
and a homomorphism of graded algebras preserves the unit, so
`SheafOfModules.GradedAlgebra.isIso_unitalHom_app_zero` applies. -/
theorem isIso_extComparison_zero : IsIso (extComparison Rc K 0) :=
  SheafOfModules.GradedAlgebra.isIso_unitalHom_app_zero
    (extSelfExteriorAlgebra Rc K).exteriorPieceZeroIsoUnit
    (extSelfExteriorAlgebra Rc K).exteriorPieceZeroIsoUnit_one
    (extSelfAlgebraPieceZeroIsoUnit Rc K)
    (fun U ↦ extSelfAlgebraPieceZeroIsoUnit_hom_val_app_one Rc K U.unop) _

end DCAG.RegularSequence.KoszulChainData
