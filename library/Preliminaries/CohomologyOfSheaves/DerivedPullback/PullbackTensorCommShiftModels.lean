/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorCommShiftModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Shift.CommShiftTwoPrecompIso
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftReduction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftRightComparison

/-!
# The comparison of derived pullback and tensor product on K-flat complexes commutes with the shifts

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The isomorphism
`Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` on K-flat objects of the homotopy category commutes with the
shifts in both variables. It is a composite of eight transformations of bifunctors with this
property.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.restrictBothMap_modelsComparison_eq`: the comparison as a
  composite.
* `DCAG.Cohomology.DerivedPullbackTensor.modelsComparisonCommShift₂`: the commutation with the
  shifts.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

attribute [local instance] HasDerivedCategory.standard

open AlgebraicGeometry.RingedSpace.KFlatDerivedPullback (Modules)
open CochainComplex.KFlatBifunctor (kFlatComplexes kFlatQuotient kFlatQuotientCommShift
  kFlatQuotientCompQIso kFlatQuotientCompQIso_commShift)
open NatTrans.CommShift₂ (restrictBoth restrictBothMap precompPairIso)

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.Tensor.ringSheaf

attribute [local instance] modulePullback_preservesAntidiagonalCoproducts

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The inclusion of the K-flat complexes of `O_Y`-modules into the complexes. It is reducible since
it only abbreviates the inclusion of a full subcategory. -/
abbrev kFlatComplexesιY := (kFlatComplexesOn Y).ι

/-! ### The eight parts of the comparison -/

/-- The first part of the comparison commutes with the shifts in both variables. -/
theorem modelsFactor₁_commShift₂ :
    letI := kFlatQuotientCommShift (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)
    letI := curryModelsPullbackOfTensorCommShift₂Int f
    letI := curriedModelsPullbackOfTensorCommShift₂Int f
    NatTrans.CommShift₂Int
      (restrictBothMap (kFlatQuotientY (Y := Y)) (curryModelsPullbackOfTensorIso f).inv) := by
  let := kFlatQuotientCommShift (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)
  let := curriedModelsPullbackOfTensorCommShift₂Int f
  let := curryModelsPullbackOfTensorCommShift₂Int f
  let := Functor.CommShift₂.ofIsoInt_commShift₂ (curryModelsPullbackOfTensorIso f)
  let := NatTrans.CommShift₂.of_iso_invInt (curryModelsPullbackOfTensorIso f)
  infer_instance

/-- The second part of the comparison commutes with the shifts in both variables. -/
theorem modelsFactor₂_commShift₂ :
    letI := kFlatQuotientCommShift (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)
    letI := curriedPullbackOfTensorCommShift₂Int f
    NatTrans.CommShift₂Int (precompPairIso (G := curriedPullbackOfTensor f)
      (kFlatQuotientCompQIso (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf))).hom := by
  let := kFlatQuotientCommShift (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)
  let := curriedPullbackOfTensorCommShift₂Int f
  let := kFlatQuotientCompQIso_commShift (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)
  infer_instance

/-- The third part of the comparison commutes with the shifts in both variables. -/
theorem modelsFactor₃_commShift₂ :
    letI := curryComplexesPullbackOfTensorCommShift₂Int f
    letI := curriedComplexesPullbackOfTensorCommShift₂Int f
    NatTrans.CommShift₂Int
      (restrictBothMap (kFlatComplexesιY (Y := Y)) (curryComplexesPullbackOfTensorIso f).hom) := by
  let := curriedComplexesPullbackOfTensorCommShift₂Int f
  let := curryComplexesPullbackOfTensorCommShift₂Int f
  let := Functor.CommShift₂.ofIsoInt_commShift₂ (curryComplexesPullbackOfTensorIso f)
  infer_instance

/-- The fourth part of the comparison commutes with the shift in the second variable. -/
theorem modelsFactor₄_app (K₁ : (kFlatComplexesOn Y).FullSubcategory) :
    letI := curryComplexesPullbackOfTensorCommShift₂Int f
    letI := curryComplexesTotalPullbackCommShift₂Int f
    NatTrans.CommShift ((restrictBothMap (kFlatComplexesιY (Y := Y))
      (Functor.curry.map (leftComparison f))).app K₁) ℤ :=
  let := curryComplexesPullbackOfTensorCommShift₂Int f
  let := curryComplexesTotalPullbackCommShift₂Int f
  NatTrans.CommShift₂.restrictBothMap_app_commShift _ _ K₁
    ((leftComparisonCommShift₂ f).commShift_app ((kFlatComplexesιY (Y := Y)).obj K₁))

/-- The fourth part of the comparison commutes with the shift in the first variable. -/
theorem modelsFactor₄_flipApp (K₂ : (kFlatComplexesOn Y).FullSubcategory) :
    letI := curryComplexesPullbackOfTensorCommShift₂Int f
    letI := curryComplexesTotalPullbackCommShift₂Int f
    NatTrans.CommShift ((restrictBothMap (kFlatComplexesιY (Y := Y))
      (Functor.curry.map (leftComparison f))).flipApp K₂) ℤ :=
  let := curryComplexesPullbackOfTensorCommShift₂Int f
  let := curryComplexesTotalPullbackCommShift₂Int f
  NatTrans.CommShift₂.restrictBothMap_flipApp_commShift _ _ K₂
    ((leftComparisonCommShift₂ f).commShift_flipApp ((kFlatComplexesιY (Y := Y)).obj K₂))

/-- `rightComparison` is invertible on pairs of K-flat complexes. -/
instance isIso_restrictBothMap_rightComparison :
    IsIso (restrictBothMap (kFlatComplexesιY (Y := Y))
      (Functor.curry.map (rightComparison f))) := by
  have h₂ : ∀ K₁ K₂, IsIso (((restrictBothMap (kFlatComplexesιY (Y := Y))
      (Functor.curry.map (rightComparison f))).app K₁).app K₂) := fun K₁ K₂ ↦
    isIso_rightComparison_app f K₁.obj K₂.obj K₁.property K₂.property
  have h₁ : ∀ K₁, IsIso ((restrictBothMap (kFlatComplexesιY (Y := Y))
      (Functor.curry.map (rightComparison f))).app K₁) := fun K₁ ↦
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (h₂ K₁)
  exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ h₁

/-- The fifth part of the comparison commutes with the shift in the second variable. -/
theorem modelsFactor₅_app (K₁ : (kFlatComplexesOn Y).FullSubcategory) :
    letI := curryComplexesTensorOfPullbacksCommShift₂Int f
    letI := curryComplexesTotalPullbackCommShift₂Int f
    NatTrans.CommShift ((inv (restrictBothMap (kFlatComplexesιY (Y := Y))
      (Functor.curry.map (rightComparison f)))).app K₁) ℤ :=
  let := curryComplexesTensorOfPullbacksCommShift₂Int f
  let := curryComplexesTotalPullbackCommShift₂Int f
  NatTrans.CommShift₂.restrictBothMap_inv_app_commShift _ _ K₁
    ((rightComparisonCommShift₂ f).commShift_app ((kFlatComplexesιY (Y := Y)).obj K₁))

/-- The fifth part of the comparison commutes with the shift in the first variable. -/
theorem modelsFactor₅_flipApp (K₂ : (kFlatComplexesOn Y).FullSubcategory) :
    letI := curryComplexesTensorOfPullbacksCommShift₂Int f
    letI := curryComplexesTotalPullbackCommShift₂Int f
    NatTrans.CommShift ((inv (restrictBothMap (kFlatComplexesιY (Y := Y))
      (Functor.curry.map (rightComparison f)))).flipApp K₂) ℤ :=
  let := curryComplexesTensorOfPullbacksCommShift₂Int f
  let := curryComplexesTotalPullbackCommShift₂Int f
  NatTrans.CommShift₂.restrictBothMap_inv_flipApp_commShift _ _ K₂
    ((rightComparisonCommShift₂ f).commShift_flipApp ((kFlatComplexesιY (Y := Y)).obj K₂))

/-- The sixth part of the comparison commutes with the shifts in both variables. -/
theorem modelsFactor₆_commShift₂ :
    letI := curryComplexesTensorOfPullbacksCommShift₂Int f
    letI := curriedComplexesTensorOfPullbacksCommShift₂Int f
    NatTrans.CommShift₂Int
      (restrictBothMap (kFlatComplexesιY (Y := Y))
        (curryComplexesTensorOfPullbacksIso f).inv) := by
  let := curriedComplexesTensorOfPullbacksCommShift₂Int f
  let := curryComplexesTensorOfPullbacksCommShift₂Int f
  let := Functor.CommShift₂.ofIsoInt_commShift₂ (curryComplexesTensorOfPullbacksIso f)
  let := NatTrans.CommShift₂.of_iso_invInt (curryComplexesTensorOfPullbacksIso f)
  infer_instance

/-- The seventh part of the comparison commutes with the shifts in both variables. -/
theorem modelsFactor₇_commShift₂ :
    letI := kFlatQuotientCommShift (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)
    letI := curriedTensorOfPullbacksCommShift₂Int f
    NatTrans.CommShift₂Int (precompPairIso (G := curriedTensorOfPullbacks f)
      (kFlatQuotientCompQIso (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).symm).hom := by
  let := kFlatQuotientCommShift (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)
  let := curriedTensorOfPullbacksCommShift₂Int f
  let := kFlatQuotientCompQIso_commShift (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)
  infer_instance

/-- The eighth part of the comparison commutes with the shifts in both variables. -/
theorem modelsFactor₈_commShift₂ :
    letI := kFlatQuotientCommShift (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)
    letI := curryModelsTensorOfPullbacksCommShift₂Int f
    letI := curriedModelsTensorOfPullbacksCommShift₂Int f
    NatTrans.CommShift₂Int
      (restrictBothMap (kFlatQuotientY (Y := Y)) (curryModelsTensorOfPullbacksIso f).hom) := by
  let := kFlatQuotientCommShift (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)
  let := curriedModelsTensorOfPullbacksCommShift₂Int f
  let := curryModelsTensorOfPullbacksCommShift₂Int f
  let := Functor.CommShift₂.ofIsoInt_commShift₂ (curryModelsTensorOfPullbacksIso f)
  infer_instance

/-! ### The comparison -/

/-- The bifunctor `Lf^*(- ⊗^L -)` on a pair of morphisms is the composite of its values in each
variable. -/
theorem pullbackOfTensor_map_prod {K K' L L' : DerivedCategory (Modules Y)} (x : K ⟶ K')
    (y : L ⟶ L') :
    (pullbackOfTensor f).map (x ×ₘ y) =
      ((curriedPullbackOfTensor f).map x).app L ≫ ((curriedPullbackOfTensor f).obj K').map y :=
  (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map_comp _ _

/-- The bifunctor `Lf^*(-) ⊗^L Lf^*(-)` on a pair of morphisms is the composite of its values in
each variable. -/
theorem tensorOfPullbacks_map_prod {K K' L L' : DerivedCategory (Modules Y)} (x : K ⟶ K')
    (y : L ⟶ L') :
    (tensorOfPullbacks f).map (x ×ₘ y) =
      ((curriedTensorOfPullbacks f).map x).app L ≫ ((curriedTensorOfPullbacks f).obj K').map y :=
  rfl

/-- The right comparison is invertible at a pair of K-flat complexes. -/
instance isIso_rightComparison_app_kFlat (K₁ K₂ : (kFlatComplexesOn Y).FullSubcategory) :
    IsIso ((rightComparison f).app (K₁.obj, K₂.obj)) :=
  isIso_rightComparison_app f K₁.obj K₂.obj K₁.property K₂.property

/-- The components of the inverse of the right comparison on pairs of K-flat complexes. -/
theorem inv_restrictBothMap_rightComparison_app_app
    (K₁ K₂ : (kFlatComplexesOn Y).FullSubcategory) :
    ((inv (restrictBothMap (kFlatComplexesιY (Y := Y))
      (Functor.curry.map (rightComparison f)))).app K₁).app K₂ =
      inv ((rightComparison f).app (K₁.obj, K₂.obj)) :=
  IsIso.eq_inv_of_hom_inv_id <| congrArg (fun t ↦ NatTrans.app (NatTrans.app t K₁) K₂)
    (IsIso.hom_inv_id (restrictBothMap (kFlatComplexesιY (Y := Y))
      (Functor.curry.map (rightComparison f))))

/-- The components of the inverse of `curryModelsPullbackOfTensorIso f` are identities. -/
theorem curryModelsPullbackOfTensorIso_inv_app_app (K L) :
    ((curryModelsPullbackOfTensorIso f).inv.app K).app L = 𝟙 _ :=
  rfl

/-- The components of `curryModelsTensorOfPullbacksIso f` are identities. -/
theorem curryModelsTensorOfPullbacksIso_hom_app_app (K L) :
    ((curryModelsTensorOfPullbacksIso f).hom.app K).app L = 𝟙 _ :=
  rfl

/-- The components of `curryComplexesPullbackOfTensorIso f` are identities. -/
theorem curryComplexesPullbackOfTensorIso_hom_app_app (K L : CochainComplex (Modules Y) ℤ) :
    ((curryComplexesPullbackOfTensorIso f).hom.app K).app L = 𝟙 _ :=
  Category.id_comp (𝟙 _)

/-- The components of the inverse of `curryComplexesTensorOfPullbacksIso f` are identities. -/
theorem curryComplexesTensorOfPullbacksIso_inv_app_app (K L : CochainComplex (Modules Y) ℤ) :
    ((curryComplexesTensorOfPullbacksIso f).inv.app K).app L = 𝟙 _ :=
  Category.id_comp (𝟙 _)

/-- A composite of four morphisms against the same composite interleaved with identities. -/
theorem comp_eq_id_comp_interleaved {C : Type*} [Category C] {A B D E F : C} (a : A ⟶ B)
    (l : B ⟶ D) (r : D ⟶ E) (b : E ⟶ F) :
    a ≫ (l ≫ r) ≫ b = 𝟙 A ≫ a ≫ 𝟙 B ≫ l ≫ r ≫ 𝟙 E ≫ b ≫ 𝟙 F := by
  simp

/-- On pairs of K-flat complexes, the isomorphism `modelsComparison f` is the composite of its eight
parts. -/
theorem restrictBothMap_modelsComparison_eq :
    restrictBothMap (kFlatQuotientY (Y := Y)) (Functor.curry.map (modelsComparison f).hom) =
      restrictBothMap (kFlatQuotientY (Y := Y)) (curryModelsPullbackOfTensorIso f).inv ≫
        (precompPairIso (G := curriedPullbackOfTensor f)
          (kFlatQuotientCompQIso (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf))).hom ≫
        restrictBothMap (kFlatComplexesιY (Y := Y)) (curryComplexesPullbackOfTensorIso f).hom ≫
        restrictBothMap (kFlatComplexesιY (Y := Y)) (Functor.curry.map (leftComparison f)) ≫
        inv (restrictBothMap (kFlatComplexesιY (Y := Y))
          (Functor.curry.map (rightComparison f))) ≫
        restrictBothMap (kFlatComplexesιY (Y := Y)) (curryComplexesTensorOfPullbacksIso f).inv ≫
        (precompPairIso (G := curriedTensorOfPullbacks f)
          (kFlatQuotientCompQIso (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).symm).hom ≫
        restrictBothMap (kFlatQuotientY (Y := Y)) (curryModelsTensorOfPullbacksIso f).hom := by
  ext K₁ K₂
  change (modelsComparison f).hom.app ((kFlatQuotientY (Y := Y)).obj K₁,
      (kFlatQuotientY (Y := Y)).obj K₂) =
    ((restrictBothMap (kFlatQuotientY (Y := Y)) (curryModelsPullbackOfTensorIso f).inv).app
        K₁).app K₂ ≫
      (((precompPairIso (G := curriedPullbackOfTensor f)
        (kFlatQuotientCompQIso (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf))).hom.app
          K₁).app K₂) ≫
      ((restrictBothMap (kFlatComplexesιY (Y := Y))
        (curryComplexesPullbackOfTensorIso f).hom).app K₁).app K₂ ≫
      ((restrictBothMap (kFlatComplexesιY (Y := Y))
        (Functor.curry.map (leftComparison f))).app K₁).app K₂ ≫
      ((inv (restrictBothMap (kFlatComplexesιY (Y := Y))
        (Functor.curry.map (rightComparison f)))).app K₁).app K₂ ≫
      ((restrictBothMap (kFlatComplexesιY (Y := Y))
        (curryComplexesTensorOfPullbacksIso f).inv).app K₁).app K₂ ≫
      (((precompPairIso (G := curriedTensorOfPullbacks f)
        (kFlatQuotientCompQIso (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).symm).hom.app
          K₁).app K₂) ≫
      ((restrictBothMap (kFlatQuotientY (Y := Y)) (curryModelsTensorOfPullbacksIso f).hom).app
        K₁).app K₂
  simp only [modelsComparison_hom_app_kFlatQuotient, pullbackOfTensor_map_prod,
    tensorOfPullbacks_map_prod, inv_restrictBothMap_rightComparison_app_app,
    NatTrans.CommShift₂.precompPairIso_hom_app_app,
    NatTrans.CommShift₂.restrictBothMap_app_app, curryModelsPullbackOfTensorIso_inv_app_app,
    curryModelsTensorOfPullbacksIso_hom_app_app, curryComplexesPullbackOfTensorIso_hom_app_app,
    curryComplexesTensorOfPullbacksIso_inv_app_app, Functor.curry_map_app_app, Iso.symm_hom]
  exact comp_eq_id_comp_interleaved _ _ _ _

/-- For each K-flat complex `K₁`, the isomorphism `modelsComparison f` on K-flat complexes commutes
with the shift in the second variable. -/
theorem modelsComparison_restrict_app_commShift (K₁ : (kFlatComplexesOn Y).FullSubcategory) :
    letI := kFlatQuotientCommShift (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)
    letI := curryModelsPullbackOfTensorCommShift₂Int f
    letI := curryModelsTensorOfPullbacksCommShift₂Int f
    NatTrans.CommShift (Functor.whiskerLeft (kFlatQuotientY (Y := Y))
      ((Functor.curry.map (modelsComparison f).hom).app ((kFlatQuotientY (Y := Y)).obj K₁))) ℤ := by
  let := kFlatQuotientCommShift (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)
  let := curryModelsPullbackOfTensorCommShift₂Int f
  let := curryModelsTensorOfPullbacksCommShift₂Int f
  change NatTrans.CommShift ((restrictBothMap (kFlatQuotientY (Y := Y))
    (Functor.curry.map (modelsComparison f).hom)).app K₁) ℤ
  rw [restrictBothMap_modelsComparison_eq f]
  exact NatTrans.commShift_comp_of_eq_data _ _ ((modelsFactor₁_commShift₂ f).commShift_app K₁)
    (NatTrans.commShift_comp_of_eq_data _ _ ((modelsFactor₂_commShift₂ f).commShift_app K₁)
    (NatTrans.commShift_comp_of_eq_data _ _ ((modelsFactor₃_commShift₂ f).commShift_app K₁)
    (NatTrans.commShift_comp_of_eq_data _ _ (modelsFactor₄_app f K₁)
    (NatTrans.commShift_comp_of_eq_data _ _ (modelsFactor₅_app f K₁)
    (NatTrans.commShift_comp_of_eq_data _ _ ((modelsFactor₆_commShift₂ f).commShift_app K₁)
    (NatTrans.commShift_comp_of_eq_data _ _ ((modelsFactor₇_commShift₂ f).commShift_app K₁)
      ((modelsFactor₈_commShift₂ f).commShift_app K₁)))))))

/-- For each K-flat complex `K₂`, the isomorphism `modelsComparison f` on K-flat complexes commutes
with the shift in the first variable. -/
theorem modelsComparison_restrict_flipApp_commShift
    (K₂ : (kFlatComplexesOn Y).FullSubcategory) :
    letI := kFlatQuotientCommShift (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)
    letI := curryModelsPullbackOfTensorCommShift₂Int f
    letI := curryModelsTensorOfPullbacksCommShift₂Int f
    NatTrans.CommShift (Functor.whiskerLeft (kFlatQuotientY (Y := Y))
      ((Functor.curry.map (modelsComparison f).hom).flipApp
        ((kFlatQuotientY (Y := Y)).obj K₂))) ℤ := by
  let := kFlatQuotientCommShift (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)
  let := curryModelsPullbackOfTensorCommShift₂Int f
  let := curryModelsTensorOfPullbacksCommShift₂Int f
  change NatTrans.CommShift ((restrictBothMap (kFlatQuotientY (Y := Y))
    (Functor.curry.map (modelsComparison f).hom)).flipApp K₂) ℤ
  rw [restrictBothMap_modelsComparison_eq f]
  exact NatTrans.commShift_comp_of_eq_data _ _ ((modelsFactor₁_commShift₂ f).commShift_flipApp K₂)
    (NatTrans.commShift_comp_of_eq_data _ _ ((modelsFactor₂_commShift₂ f).commShift_flipApp K₂)
    (NatTrans.commShift_comp_of_eq_data _ _ ((modelsFactor₃_commShift₂ f).commShift_flipApp K₂)
    (NatTrans.commShift_comp_of_eq_data _ _ (modelsFactor₄_flipApp f K₂)
    (NatTrans.commShift_comp_of_eq_data _ _ (modelsFactor₅_flipApp f K₂)
    (NatTrans.commShift_comp_of_eq_data _ _ ((modelsFactor₆_commShift₂ f).commShift_flipApp K₂)
    (NatTrans.commShift_comp_of_eq_data _ _ ((modelsFactor₇_commShift₂ f).commShift_flipApp K₂)
      ((modelsFactor₈_commShift₂ f).commShift_flipApp K₂)))))))

/-- The isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` on K-flat objects of the homotopy category
commutes with the shifts in both variables. -/
theorem modelsComparisonCommShift₂ : ModelsComparisonCommShift₂ f := by
  let := kFlatQuotientCommShift (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)
  let := curryModelsPullbackOfTensorCommShift₂Int f
  let := curryModelsTensorOfPullbacksCommShift₂Int f
  exact NatTrans.CommShift₂.of_essSurj _ _ (kFlatQuotientY (Y := Y)) (kFlatQuotientY (Y := Y))
    (modelsComparison_restrict_app_commShift f) (modelsComparison_restrict_flipApp_commShift f)

end DCAG.Cohomology.DerivedPullbackTensor

end
