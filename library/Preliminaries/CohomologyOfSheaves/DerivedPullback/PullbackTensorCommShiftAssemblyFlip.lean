/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorCommShiftAssemblyFlip.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Shift.CommShiftAssocChain
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftAssembly

/-!
# The first comparison commutes with the shifts

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The morphism
`Lf^*(K ⊗^L L) ⟶ f^* Tot(K ⊗ L)`, for complexes `K` and `L` of `O_Y`-modules, commutes with the
shifts in both variables.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.derivedToTensorPinnedFlipApp`: the morphism
  `K ⊗^L L ⟶ Tot(K ⊗ L)`, natural in `K`.
* `DCAG.Cohomology.DerivedPullbackTensor.leftComparisonPinnedFlipApp`: the comparison, natural in
  `K`, as a composite.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.leftComparisonCommShift₂`: the commutation with the shifts.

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

/-! ### The morphism from the derived to the total tensor product in the first variable -/

section OneSpace

variable (Z : RingedSpace.{u, u})
  [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  (L : CochainComplex (Modules Z) ℤ)

/-- The morphism `K ⊗^L L ⟶ Tot(K ⊗ L)`, natural in the complex `K`, between the curried
bifunctors. -/
def derivedToTensorPinnedFlipApp :
    (curriedComplexesDerivedTensor Z).flip.obj L ⟶ (curriedComplexesTotal Z).flip.obj L :=
  ((Functor.CommShift₂.flipIso (curryComplexesDerivedTensorIso Z)).app L).hom ≫
    (Functor.curry.map (derivedToTensorNatTrans Z)).flipApp L ≫
      ((Functor.CommShift₂.flipIso (curryComplexesTotalIso Z)).app L).inv

/-- The components of `derivedToTensorPinnedFlipApp` are those of `derivedToTensorNatTrans`. -/
theorem derivedToTensorPinnedFlipApp_app (K : CochainComplex (Modules Z) ℤ) :
    (derivedToTensorPinnedFlipApp Z L).app K = (derivedToTensorNatTrans Z).app (K, L) :=
  id_comp_id ((derivedToTensorNatTrans Z).app (K, L))

/-- The morphism `K ⊗^L L ⟶ Tot(K ⊗ L)`, natural in `K`, followed by the isomorphism of the two
forms of its target, commutes with the shift. -/
theorem derivedToTensorPinnedFlipAppTail_commShift :
    (letI := curriedComplexesTotalCommShift₂Int Z
    letI := curryComplexesDerivedTensorCommShift₂Int Z
    NatTrans.CommShift ((Functor.curry.map (derivedToTensorNatTrans Z)).flipApp L ≫
      ((Functor.CommShift₂.flipIso (curryComplexesTotalIso Z)).app L).inv) ℤ) := by
  let := curriedComplexesTotalCommShift₂Int Z
  let := curryComplexesDerivedTensorCommShift₂Int Z
  let := curryComplexesTotalCommShift₂Int Z
  let := Functor.CommShift.ofIso_compatibility
    ((Functor.CommShift₂.flipIso (curryComplexesTotalIso Z)).app L) ℤ
  let := (derivedToTensorCommShift₂ Z).commShift_flipApp L
  infer_instance

/-- The transformation `derivedToTensorPinnedFlipApp` commutes with the shift. -/
theorem derivedToTensorPinnedFlipApp_commShift :
    (letI := curriedComplexesDerivedTensorCommShift₂Int Z
    letI := curriedComplexesTotalCommShift₂Int Z
    NatTrans.CommShift (derivedToTensorPinnedFlipApp Z L) ℤ) := by
  let := curriedComplexesDerivedTensorCommShift₂Int Z
  let := curriedComplexesTotalCommShift₂Int Z
  let := curryComplexesDerivedTensorCommShift₂Int Z
  let := Functor.CommShift.ofIso_compatibility
    ((Functor.CommShift₂.flipIso (curryComplexesDerivedTensorIso Z)).app L) ℤ
  let := derivedToTensorPinnedFlipAppTail_commShift Z L
  unfold derivedToTensorPinnedFlipApp
  infer_instance

end OneSpace

/-! ### The first comparison in the first variable -/

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  (L : CochainComplex (Modules Y) ℤ)

/-- The morphism `Lf^*(K ⊗^L L) ⟶ f^* Tot(K ⊗ L)`, natural in the complex `K`, as a composite of
four transformations. -/
def leftComparisonPinnedFlipApp :
    (curriedComplexesPullbackOfTensor f).flip.obj L ⟶
      (curriedComplexesTotalPullback f).flip.obj L :=
  (Functor.associator DerivedCategory.Q
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).flip.obj
        (DerivedCategory.Q.obj L)) (derivedPullback f)).inv ≫
    Functor.whiskerRight (derivedToTensorPinnedFlipApp Y L) (derivedPullback f) ≫
      (Functor.associator ((tensorComplexBifunctorOn Y).flip.obj L) DerivedCategory.Q
        (derivedPullback f)).hom ≫
        Functor.whiskerLeft ((tensorComplexBifunctorOn Y).flip.obj L)
          (derivedPullbackNatTrans f)

/-- The transformation `leftComparisonPinnedFlipApp` commutes with the shift. -/
theorem leftComparisonPinnedFlipApp_commShift :
    (letI := curriedComplexesPullbackOfTensorCommShift₂Int f
    letI := curriedComplexesTotalPullbackCommShift₂Int f
    NatTrans.CommShift (leftComparisonPinnedFlipApp f L) ℤ) := by
  let := instCommShiftDerivedPullback f
  let : ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).flip.obj
      (DerivedCategory.Q.obj L)).CommShift ℤ :=
    (derivedTensorCommShift₂Int Y).commShiftFlipObj _
  let : ((tensorComplexBifunctorOn Y).flip.obj L).CommShift ℤ :=
    (inferInstance : (tensorComplexBifunctorOn Y).CommShift₂Int).commShiftFlipObj L
  let := curriedComplexesDerivedTensorCommShift₂Int Y
  let := curriedComplexesTotalCommShift₂Int Y
  exact NatTrans.commShift_assocChain DerivedCategory.Q
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf).flip.obj
      (DerivedCategory.Q.obj L)) (derivedPullback f)
    ((tensorComplexBifunctorOn Y).flip.obj L) DerivedCategory.Q
    (pullbackComplex f ⋙ DerivedCategory.Q) (derivedToTensorPinnedFlipApp Y L)
    (derivedPullbackNatTrans f) (derivedToTensorPinnedFlipApp_commShift Y L)
    (derivedPullbackNatTrans_commShift f)

/-- The transformation `leftComparisonPinnedFlipApp` is the comparison `leftComparison`, natural in
the first variable, under the isomorphisms of curried forms. -/
theorem leftComparisonPinnedFlipApp_eq_curryFlipApp :
    leftComparisonPinnedFlipApp f L =
      ((Functor.CommShift₂.flipIso (curryComplexesPullbackOfTensorIso f)).app L).hom ≫
        (Functor.curry.map (leftComparison f)).flipApp L ≫
          ((Functor.CommShift₂.flipIso (curryComplexesTotalPullbackIso f)).app L).inv := by
  ext K
  exact id_paste
    ((derivedPullbackNatTrans f).app (((tensorComplexBifunctorOn Y).flip.obj L).obj K))
    (congrArg (fun v ↦ (derivedPullback f).map v) (derivedToTensorPinnedFlipApp_app Y L K))

/-- For each complex `L`, the morphism `Lf^*(K ⊗^L L) ⟶ f^* Tot(K ⊗ L)`, natural in `K`, commutes
with the shift. -/
theorem leftComparisonCurryFlipApp_commShift :
    (letI := curryComplexesPullbackOfTensorCommShift₂Int f
    letI := curryComplexesTotalPullbackCommShift₂Int f
    NatTrans.CommShift ((Functor.curry.map (leftComparison f)).flipApp L) ℤ) := by
  let := curryComplexesPullbackOfTensorCommShift₂Int f
  let := curryComplexesTotalPullbackCommShift₂Int f
  let := curriedComplexesPullbackOfTensorCommShift₂Int f
  let := curriedComplexesTotalPullbackCommShift₂Int f
  let := Functor.CommShift.ofIso_compatibility
    ((Functor.CommShift₂.flipIso (curryComplexesPullbackOfTensorIso f)).app L) ℤ
  let := Functor.CommShift.ofIso_compatibility
    ((Functor.CommShift₂.flipIso (curryComplexesTotalPullbackIso f)).app L) ℤ
  let := leftComparisonPinnedFlipApp_commShift f L
  exact NatTrans.commShift_of_eq
    (eq_inv_comp_comp_hom
      ((Functor.CommShift₂.flipIso (curryComplexesPullbackOfTensorIso f)).app L)
      ((Functor.CommShift₂.flipIso (curryComplexesTotalPullbackIso f)).app L)
      (leftComparisonPinnedFlipApp_eq_curryFlipApp f L))

/-- The morphism `Lf^*(K ⊗^L L) ⟶ f^* Tot(K ⊗ L)`, for complexes `K` and `L` of `O_Y`-modules,
commutes with the shifts in both variables. -/
theorem leftComparisonCommShift₂ :
    LeftComparisonCommShift₂ f :=
  letI := curryComplexesPullbackOfTensorCommShift₂Int f
  letI := curryComplexesTotalPullbackCommShift₂Int f
  { commShift_app := leftComparisonCurryApp_commShift f
    commShift_flipApp := leftComparisonCurryFlipApp_commShift f }

end DCAG.Cohomology.DerivedPullbackTensor

end
