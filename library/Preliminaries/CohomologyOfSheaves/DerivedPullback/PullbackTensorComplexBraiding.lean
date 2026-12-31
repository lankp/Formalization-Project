/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorComplexBraiding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComplexAssociator
public import Preliminaries.MoreOnAlgebra.MapHomologicalComplexBraided
public import Preliminaries.ModulesOnSites.Sheaf.PullbackSheafTensorBraided

/-!
# The pullback of a total tensor product and the symmetry

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The isomorphism
`Tot(f^* K ⊗ f^* L) ≅ f^* Tot(K ⊗ L)` for complexes of `O_Y`-modules is compatible with the
symmetries. The symmetry of the total tensor product has the sign `(-1)^(pq)` in bidegree `(p, q)`.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIso_braiding`: the compatibility.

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
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal CochainComplex.symmetricCategory

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The pullback `f^*` of sheaves of modules as a braided monoidal functor, with the monoidal
structure `liftMonoidal`. -/
@[instance_reducible] local instance liftBraided :
    (DCAG.KFlat.modulePullback f).Braided :=
  letI := DCAG.PullbackSheafTensor.liftLaxBraided f
  { toMonoidal := liftMonoidal f
    braided := Functor.LaxBraided.braided }

/-- The morphisms `μ : f^* K ⊗ f^* L ⟶ f^*(K ⊗ L)` for complexes satisfy `μ ≫ f^* β = β ≫ μ` for the
symmetries `β`. -/
theorem pullbackTensorComplexIso_braiding
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    pullbackTensorComplexMu f K L ≫ (pullbackComplex f).map (β_ K L).hom =
      (β_ ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)).hom ≫
        pullbackTensorComplexMu f L K := by
  simp only [pullbackTensorComplexMu_eq_tensorator]
  exact Functor.mapHomologicalComplexTensorator_braiding
    (DCAG.KFlat.modulePullback f) K L

end DCAG.Cohomology.DerivedPullbackTensor

end
