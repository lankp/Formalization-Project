/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/LeftComparisonAlongAComposite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison

/-!
# Naturality of the morphism from the derived to the total tensor product

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.derivedToTensorNatTrans_naturality_prod`: for complexes `K`
  and `L` of modules on a ringed space, the morphism `K ⊗^L L ⟶ Tot(K ⊗ L)` is natural in both
  variables.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

/-! ### The comparisons at a pair of cochain complexes -/

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback

section OneSpace

variable (W : RingedSpace.{u, u})
  [HasSheafify (Opens.grothendieckTopology W.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology W.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- For complexes `K` and `L` of modules on a ringed space, the canonical morphism
`K ⊗^L L ⟶ Tot(K ⊗ L)` is natural in both variables. -/
theorem derivedToTensorNatTrans_naturality_prod
    {K K' L L' : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules W) ℤ}
    (a : K ⟶ K') (b : L ⟶ L') :
    (Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.sheaf)).map
        (DerivedCategory.Q.map a ×ₘ DerivedCategory.Q.map b) ≫
      (derivedToTensorNatTrans W).app (K', L') =
      (derivedToTensorNatTrans W).app (K, L) ≫
        DerivedCategory.Q.map
          ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor W.sheaf)).map (a ×ₘ b)) :=
  (derivedToTensorNatTrans W).naturality (a ×ₘ b)

end OneSpace

end DCAG.Cohomology.DerivedPullbackTensor

end
