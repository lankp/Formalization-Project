/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorCommShiftAssembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftFlipApp
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftLegs

/-!
# The first comparison commutes with the shift in the second variable

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The morphism
`Lf^*(K ⊗^L L) ⟶ f^* Tot(K ⊗ L)`, natural in the complex `L`, commutes with the shift. It is a
composite of the morphism `K ⊗^L L ⟶ Tot(K ⊗ L)` and the comparison of `Lf^*` with `f^*`.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.derivedToTensorPinnedApp`: the morphism
  `K ⊗^L L ⟶ Tot(K ⊗ L)`, natural in `L`.
* `DCAG.Cohomology.DerivedPullbackTensor.leftComparisonPinnedApp`: the comparison, natural in `L`,
  as a composite.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.leftComparisonCurryApp_commShift`: the commutation with the
  shift.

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
open DCAG.Cohomology.KFlatDerivedPullback (instCommShiftDerivedPullback)
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.Tensor.ringSheaf

/-- A morphism is its composite with the identities of its source and target. -/
lemma id_comp_id {D : Type*} [Category D] {A B : D} (g : A ⟶ B) :
    𝟙 A ≫ g ≫ 𝟙 B = g := by
  simp

/-- A composite of two morphisms with identities in between, for equal first morphisms. -/
lemma id_paste {D : Type*} [Category D] {A B C : D} {g g' : A ⟶ B} (u : B ⟶ C)
    (h : g = g') : 𝟙 A ≫ g ≫ 𝟙 B ≫ u = 𝟙 A ≫ (g' ≫ u) ≫ 𝟙 C := by
  rw [h]
  simp

/-- Reading a conjugation by two isomorphisms backwards. -/
lemma eq_inv_comp_comp_hom {D : Type*} [Category D] {A A' B B' : D}
    (a : A ≅ A') (b : B ≅ B') {x : A ⟶ B} {y : A' ⟶ B'}
    (h : x = a.hom ≫ y ≫ b.inv) : y = a.inv ≫ x ≫ b.hom := by
  rw [h]
  simp

/-! ### The morphism from the derived to the total tensor product in the second variable -/

section OneSpace

variable (Z : RingedSpace.{u, u})
  [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  (K : CochainComplex (Modules Z) ℤ)

/-- The morphism `K ⊗^L L ⟶ Tot(K ⊗ L)`, natural in the complex `L`, between the curried
bifunctors. -/
def derivedToTensorPinnedApp :
    (curriedComplexesDerivedTensor Z).obj K ⟶ (curriedComplexesTotal Z).obj K :=
  ((curryComplexesDerivedTensorIso Z).app K).hom ≫
    (Functor.curry.map (derivedToTensorNatTrans Z)).app K ≫
      ((curryComplexesTotalIso Z).app K).inv

/-- The components of `derivedToTensorPinnedApp` are those of `derivedToTensorNatTrans`. -/
theorem derivedToTensorPinnedApp_app (L : CochainComplex (Modules Z) ℤ) :
    (derivedToTensorPinnedApp Z K).app L = (derivedToTensorNatTrans Z).app (K, L) :=
  id_comp_id ((derivedToTensorNatTrans Z).app (K, L))

/-- The morphism `K ⊗^L L ⟶ Tot(K ⊗ L)`, natural in `L`, followed by the isomorphism of the two
forms of its target, commutes with the shift. -/
theorem derivedToTensorPinnedAppTail_commShift :
    (letI := curriedComplexesTotalCommShift₂Int Z
    letI := curryComplexesDerivedTensorCommShift₂Int Z
    NatTrans.CommShift ((Functor.curry.map (derivedToTensorNatTrans Z)).app K ≫
      ((curryComplexesTotalIso Z).app K).inv) ℤ) := by
  let := curriedComplexesTotalCommShift₂Int Z
  let := curryComplexesDerivedTensorCommShift₂Int Z
  let := curryComplexesTotalCommShift₂Int Z
  let := Functor.CommShift.ofIso_compatibility ((curryComplexesTotalIso Z).app K) ℤ
  let := (derivedToTensorCommShift₂ Z).commShift_app K
  infer_instance

/-- The transformation `derivedToTensorPinnedApp` commutes with the shift. -/
theorem derivedToTensorPinnedApp_commShift :
    (letI := curriedComplexesDerivedTensorCommShift₂Int Z
    letI := curriedComplexesTotalCommShift₂Int Z
    NatTrans.CommShift (derivedToTensorPinnedApp Z K) ℤ) := by
  let := curriedComplexesDerivedTensorCommShift₂Int Z
  let := curriedComplexesTotalCommShift₂Int Z
  let := curryComplexesDerivedTensorCommShift₂Int Z
  let := Functor.CommShift.ofIso_compatibility ((curryComplexesDerivedTensorIso Z).app K) ℤ
  let := derivedToTensorPinnedAppTail_commShift Z K
  unfold derivedToTensorPinnedApp
  infer_instance

end OneSpace

/-! ### The first comparison in the second variable -/

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  (K : CochainComplex (Modules Y) ℤ)

/-- The morphism `Lf^*(K ⊗^L L) ⟶ f^* Tot(K ⊗ L)`, natural in the complex `L`, as a composite of
four transformations. -/
def leftComparisonPinnedApp :
    (curriedComplexesPullbackOfTensor f).obj K ⟶ (curriedComplexesTotalPullback f).obj K :=
  (Functor.associator DerivedCategory.Q
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).obj
        (DerivedCategory.Q.obj K)) (derivedPullback f)).inv ≫
    Functor.whiskerRight (derivedToTensorPinnedApp Y K) (derivedPullback f) ≫
      (Functor.associator ((tensorComplexBifunctorOn Y).obj K) DerivedCategory.Q
        (derivedPullback f)).hom ≫
        Functor.whiskerLeft ((tensorComplexBifunctorOn Y).obj K)
          (derivedPullbackNatTrans f)

/-- The first of the four transformations of `leftComparisonPinnedApp` commutes with the shift. -/
private theorem leftSecondAssocLeft_commShift :
    letI := instCommShiftDerivedPullback f
    letI : ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).obj
        (DerivedCategory.Q.obj K)).CommShift ℤ :=
      (derivedTensorCommShift₂Int Y).commShiftObj _
    NatTrans.CommShift (Functor.associator DerivedCategory.Q
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).obj
        (DerivedCategory.Q.obj K)) (derivedPullback f)).inv ℤ := by
  infer_instance

/-- The second of the four transformations of `leftComparisonPinnedApp` commutes with the shift. -/
private theorem leftSecondDerivedToTensor_commShift :
    (letI := curriedComplexesDerivedTensorCommShift₂Int Y
    letI := curriedComplexesTotalCommShift₂Int Y
    letI := instCommShiftDerivedPullback f
    NatTrans.CommShift
      (Functor.whiskerRight (derivedToTensorPinnedApp Y K) (derivedPullback f)) ℤ) := by
  let := derivedToTensorPinnedApp_commShift Y K
  infer_instance

/-- The third of the four transformations of `leftComparisonPinnedApp` commutes with the shift. -/
private theorem leftSecondAssocRight_commShift :
    letI := instCommShiftDerivedPullback f
    letI : ((tensorComplexBifunctorOn Y).obj K).CommShift ℤ :=
      (inferInstance : (tensorComplexBifunctorOn Y).CommShift₂Int).commShiftObj K
    NatTrans.CommShift (Functor.associator ((tensorComplexBifunctorOn Y).obj K)
      DerivedCategory.Q (derivedPullback f)).hom ℤ := by
  infer_instance

omit [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The fourth of the four transformations of `leftComparisonPinnedApp` commutes with the shift. -/
private theorem leftSecondLeg_commShift :
    letI := instCommShiftDerivedPullback f
    letI : ((tensorComplexBifunctorOn Y).obj K).CommShift ℤ :=
      (inferInstance : (tensorComplexBifunctorOn Y).CommShift₂Int).commShiftObj K
    NatTrans.CommShift (Functor.whiskerLeft ((tensorComplexBifunctorOn Y).obj K)
      (derivedPullbackNatTrans f)) ℤ := by
  let := instCommShiftDerivedPullback f
  let : ((tensorComplexBifunctorOn Y).obj K).CommShift ℤ :=
    (inferInstance : (tensorComplexBifunctorOn Y).CommShift₂Int).commShiftObj K
  let := derivedPullbackNatTrans_commShift f
  infer_instance

/-- The composite of the last two transformations of `leftComparisonPinnedApp` commutes with the
shift. -/
private theorem leftSecondAssocRightLeg_commShift :
    letI := curriedComplexesTotalPullbackCommShift₂Int f
    letI := instCommShiftDerivedPullback f
    letI : ((tensorComplexBifunctorOn Y).obj K).CommShift ℤ :=
      (inferInstance : (tensorComplexBifunctorOn Y).CommShift₂Int).commShiftObj K
    NatTrans.CommShift ((Functor.associator ((tensorComplexBifunctorOn Y).obj K)
      DerivedCategory.Q (derivedPullback f)).hom ≫
      Functor.whiskerLeft ((tensorComplexBifunctorOn Y).obj K)
        (derivedPullbackNatTrans f)) ℤ := by
  let := curriedComplexesTotalPullbackCommShift₂Int f
  let := instCommShiftDerivedPullback f
  let : ((tensorComplexBifunctorOn Y).obj K).CommShift ℤ :=
    (inferInstance : (tensorComplexBifunctorOn Y).CommShift₂Int).commShiftObj K
  let := leftSecondAssocRight_commShift f K
  let := leftSecondLeg_commShift f K
  infer_instance

/-- The composite of the last three transformations of `leftComparisonPinnedApp` commutes with the
shift. -/
private theorem leftSecondDerivedToTensorAssocRightLeg_commShift :
    (letI := curriedComplexesDerivedTensorCommShift₂Int Y
    letI := curriedComplexesTotalPullbackCommShift₂Int f
    letI := instCommShiftDerivedPullback f
    letI : ((tensorComplexBifunctorOn Y).obj K).CommShift ℤ :=
      (inferInstance : (tensorComplexBifunctorOn Y).CommShift₂Int).commShiftObj K
    NatTrans.CommShift
      (Functor.whiskerRight (derivedToTensorPinnedApp Y K) (derivedPullback f) ≫
        ((Functor.associator ((tensorComplexBifunctorOn Y).obj K) DerivedCategory.Q
            (derivedPullback f)).hom ≫
          Functor.whiskerLeft ((tensorComplexBifunctorOn Y).obj K)
            (derivedPullbackNatTrans f))) ℤ) :=
  NatTrans.commShift_comp_of_eq_data _ _
    (leftSecondDerivedToTensor_commShift f K) (leftSecondAssocRightLeg_commShift f K)

/-- The transformation `leftComparisonPinnedApp` commutes with the shift. -/
theorem leftComparisonPinnedApp_commShift :
    (letI := curriedComplexesPullbackOfTensorCommShift₂Int f
    letI := curriedComplexesTotalPullbackCommShift₂Int f
    NatTrans.CommShift (leftComparisonPinnedApp f K) ℤ) :=
  NatTrans.commShift_comp_of_eq_data _ _ (leftSecondAssocLeft_commShift f K)
    (leftSecondDerivedToTensorAssocRightLeg_commShift f K)

/-- The transformation `leftComparisonPinnedApp` is the comparison `leftComparison`, natural in the
second variable, under the isomorphisms of curried forms. -/
theorem leftComparisonPinnedApp_eq_curryApp :
    leftComparisonPinnedApp f K =
      ((curryComplexesPullbackOfTensorIso f).app K).hom ≫
        (Functor.curry.map (leftComparison f)).app K ≫
          ((curryComplexesTotalPullbackIso f).app K).inv := by
  ext L
  exact id_paste
    ((derivedPullbackNatTrans f).app (((tensorComplexBifunctorOn Y).obj K).obj L))
    (congrArg (fun v ↦ (derivedPullback f).map v) (derivedToTensorPinnedApp_app Y K L))

/-- For each complex `K`, the morphism `Lf^*(K ⊗^L L) ⟶ f^* Tot(K ⊗ L)`, natural in `L`, commutes
with the shift. -/
theorem leftComparisonCurryApp_commShift :
    (letI := curryComplexesPullbackOfTensorCommShift₂Int f
    letI := curryComplexesTotalPullbackCommShift₂Int f
    NatTrans.CommShift ((Functor.curry.map (leftComparison f)).app K) ℤ) := by
  let := curryComplexesPullbackOfTensorCommShift₂Int f
  let := curryComplexesTotalPullbackCommShift₂Int f
  let := curriedComplexesPullbackOfTensorCommShift₂Int f
  let := curriedComplexesTotalPullbackCommShift₂Int f
  let := Functor.CommShift.ofIso_compatibility ((curryComplexesPullbackOfTensorIso f).app K) ℤ
  let := Functor.CommShift.ofIso_compatibility ((curryComplexesTotalPullbackIso f).app K) ℤ
  let := leftComparisonPinnedApp_commShift f K
  exact NatTrans.commShift_of_eq
    (eq_inv_comp_comp_hom ((curryComplexesPullbackOfTensorIso f).app K)
      ((curryComplexesTotalPullbackIso f).app K) (leftComparisonPinnedApp_eq_curryApp f K))

end DCAG.Cohomology.DerivedPullbackTensor

end
