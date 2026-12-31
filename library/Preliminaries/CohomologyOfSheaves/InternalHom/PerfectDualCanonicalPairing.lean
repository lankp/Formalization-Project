/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/PerfectDualCanonicalPairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedPullbackOfADual

/-!
# The dual of a perfect object and morphisms

## Main definitions

* `DCAG.SheafOfModules.derivedTensorLeftHomEquiv`: for a perfect object `K` of the derived category
  of a ringed space, the bijection `Hom(K ⊗^L A, B) = Hom(A, K^∨ ⊗^L B)`.

## References

* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  (K : DerivedCategory (StructureSheafModules Rc))

/-- For a perfect object `K` of `D(O_X)`, the bijection `Hom(K ⊗^L A, B) = Hom(A, K^∨ ⊗^L B)`. -/
def derivedTensorLeftHomEquiv (hK : (ringedSite Rc).IsPerfect K)
    (A B : DerivedCategory (StructureSheafModules Rc)) :
    (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Rc).obj K).obj A ⟶ B) ≃
      (A ⟶ ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Rc).obj
        (derivedDual Rc K)).obj B) :=
  @tensorLeftHomEquiv _ _ (DerivedMonoidal.canonicalDerivedMonoidal Rc) A (derivedDual Rc K) K B
    (@BraidedCategory.exactPairing_swap _ _ (DerivedMonoidal.canonicalDerivedMonoidal Rc)
      (DerivedMonoidal.canonicalDerivedSymmetric Rc).toBraidedCategory K (derivedDual Rc K)
      (exactPairingDerivedDualCanonical Rc K hK))

end DCAG.SheafOfModules

end
