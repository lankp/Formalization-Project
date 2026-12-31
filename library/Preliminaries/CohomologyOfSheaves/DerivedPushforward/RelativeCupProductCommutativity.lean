/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/RelativeCupProductCommutativity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparisonBraiding
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula

/-!
# Derived pullback is compatible with the symmetry of the tensor product

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The comparison
`Lf^*(K ⊗^L L) ⟶ Lf^* K ⊗^L Lf^* L` is compatible with the symmetries `K ⊗^L L ≅ L ⊗^L K` on
`D(O_Y)` and `D(O_X)`.

## Main definitions

* `DCAG.Cohomology.DerivedRelativeCupProduct.derivedBraiding`: the symmetry of the derived tensor
  product.

## Main results

* `DCAG.Cohomology.DerivedRelativeCupProduct.pullbackTensorComparisonBraided`: the compatibility.

## References

* [Stacks Project, Tag 0FP5](https://stacks.math.columbia.edu/tag/0FP5)
* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  TopologicalSpace
open scoped CategoryTheory.Prod
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.SheafOfModules.DerivedMonoidal

namespace DCAG.Cohomology.DerivedRelativeCupProduct

universe u

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] structureSheafRing

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The symmetry `G ⊗^L G' ⟶ G' ⊗^L G` of the derived tensor product on a ringed space. -/
def derivedBraiding (Z : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (G G' : DerivedCategory (Mod Z.sheaf)) :
    (Functor.uncurry.obj
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).obj (G, G') ⟶
      (Functor.uncurry.obj
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).obj (G', G) :=
  letI := canonicalDerivedMonoidal Z.sheaf
  letI := canonicalDerivedSymmetric Z.sheaf
  (β_ G G').hom

/-- The symmetry of the derived tensor product is natural in both derived modules. -/
theorem derivedBraiding_naturality (Z : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {G G' H H' : DerivedCategory (Mod Z.sheaf)} (g : G ⟶ H) (g' : G' ⟶ H') :
    (Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map
        (g ×ₘ g') ≫ derivedBraiding Z H H' =
      derivedBraiding Z G G' ≫
        (Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map
          (g' ×ₘ g) :=
  let := canonicalDerivedMonoidal Z.sheaf
  let := canonicalDerivedSymmetric Z.sheaf
  BraidedCategory.braiding_naturality g g'

/-- Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The comparison
`Lf^*(M ⊗^L N) ⟶ Lf^* M ⊗^L Lf^* N` is compatible with the symmetries of the derived tensor
products. -/
theorem pullbackTensorComparisonBraided (M N : DerivedCategory (Mod Y.sheaf)) :
    (derivedPullback f).map (derivedBraiding Y M N) ≫
        (DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison f).app (N, M) =
      (DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison f).app (M, N) ≫
        derivedBraiding X ((derivedPullback f).obj M) ((derivedPullback f).obj N) :=
  DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_braiding f M N

end DCAG.Cohomology.DerivedRelativeCupProduct

end
