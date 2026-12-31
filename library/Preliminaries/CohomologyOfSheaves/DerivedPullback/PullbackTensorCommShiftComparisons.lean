/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorCommShiftComparisons.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftComplexBifunctors

/-!
# Commutation with the shifts of the comparisons with the pulled back total tensor product

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. For complexes `K` and `L` of
`O_Y`-modules there are morphisms `Lf^*(K ⊗^L L) ⟶ f^* Tot(K ⊗ L)` and
`Lf^* K ⊗^L Lf^* L ⟶ f^* Tot(K ⊗ L)`, and on one ringed space a morphism `K ⊗^L L ⟶ Tot(K ⊗ L)`.
This file defines what it means that they commute with the shifts in each variable.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.LeftComparisonCommShift₂`,
  `DCAG.Cohomology.DerivedPullbackTensor.RightComparisonCommShift₂`,
  `DCAG.Cohomology.DerivedPullbackTensor.DerivedToTensorCommShift₂`: the conditions for the three
  morphisms.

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

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The condition that the morphism `Lf^*(K ⊗^L L) ⟶ f^* Tot(K ⊗ L)`, in curried form, commutes with
the shifts in both variables. -/
def LeftComparisonCommShift₂ : Prop :=
  haveI := curryComplexesPullbackOfTensorCommShift₂Int f
  haveI := curryComplexesTotalPullbackCommShift₂Int f
  NatTrans.CommShift₂Int (Functor.curry.map (leftComparison f))

/-- The condition that the morphism `Lf^* K ⊗^L Lf^* L ⟶ f^* Tot(K ⊗ L)`, in curried form, commutes
with the shifts in both variables. -/
def RightComparisonCommShift₂ : Prop :=
  haveI := curryComplexesTensorOfPullbacksCommShift₂Int f
  haveI := curryComplexesTotalPullbackCommShift₂Int f
  NatTrans.CommShift₂Int (Functor.curry.map (rightComparison f))

/-- The condition that the morphism `K ⊗^L L ⟶ Tot(K ⊗ L)`, in curried form, commutes with the
shifts in both variables. -/
def DerivedToTensorCommShift₂ (Z : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    Prop :=
  haveI := curryComplexesDerivedTensorCommShift₂Int Z
  haveI := curryComplexesTotalCommShift₂Int Z
  NatTrans.CommShift₂Int (Functor.curry.map (derivedToTensorNatTrans Z))

end DCAG.Cohomology.DerivedPullbackTensor

end
