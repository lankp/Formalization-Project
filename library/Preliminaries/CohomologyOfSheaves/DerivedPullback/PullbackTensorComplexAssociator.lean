/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorComplexAssociator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComplexCoherence

/-!
# The pullback of a total tensor product and the associator

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The isomorphism
`Tot(f^* K ⊗ f^* L) ≅ f^* Tot(K ⊗ L)` for complexes of `O_Y`-modules is compatible with the
associators.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorComplexMu`: the morphism
  `f^* K ⊗ f^* L ⟶ f^*(K ⊗ L)`.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIso_associator`: the compatibility.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry TopologicalSpace
open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Prod

universe u

namespace DCAG.Cohomology.DerivedPullbackTensor

attribute [local instance] abelianModulesSheafTensor monoidalModules symmetricModules
  monoidalPreadditiveModules monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The morphism `f^* K ⊗ f^* L ⟶ f^*(K ⊗ L)` for complexes, in the monoidal category of
complexes. -/
def pullbackTensorComplexMu
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (pullbackComplex f).obj K ⊗ (pullbackComplex f).obj L ⟶ (pullbackComplex f).obj (K ⊗ L) :=
  (pullbackTensorComplexIsoOfIsIso f K L).inv

/-- The morphism `pullbackTensorComplexMu` is the one of the monoidal structure of `f^*` on
complexes. -/
theorem pullbackTensorComplexMu_eq_tensorator
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    pullbackTensorComplexMu f K L =
      (Functor.mapHomologicalComplexTensorator
        (DCAG.KFlat.modulePullback f) K L).hom :=
  congrArg Iso.inv (pullbackTensorComplexIso_eq_tensorator f K L)

/-- The morphisms `μ : f^* K ⊗ f^* L ⟶ f^*(K ⊗ L)` for complexes satisfy
`(μ ▷ f^* M) ≫ μ ≫ f^* α = α ≫ (f^* K ◁ μ) ≫ μ` for the associators `α`. -/
theorem pullbackTensorComplexIso_associator
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    pullbackTensorComplexMu f K L ▷ (pullbackComplex f).obj M ≫
        pullbackTensorComplexMu f (K ⊗ L) M ≫
          (pullbackComplex f).map (α_ K L M).hom =
      (α_ ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
            ((pullbackComplex f).obj M)).hom ≫
        (pullbackComplex f).obj K ◁ pullbackTensorComplexMu f L M ≫
          pullbackTensorComplexMu f K (L ⊗ M) := by
  simp only [pullbackTensorComplexMu_eq_tensorator]
  exact Functor.mapHomologicalComplexTensorator_associativity
    (DCAG.KFlat.modulePullback f) K L M

end DCAG.Cohomology.DerivedPullbackTensor

end
