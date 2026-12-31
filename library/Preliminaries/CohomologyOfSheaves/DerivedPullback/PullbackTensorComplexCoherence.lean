/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorComplexCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorMonoidalLift
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictSheafTensorAgree
public import Preliminaries.ModulesOnSites.Sheaf.PullbackSheafTensorMonoidal

/-!
# The pullback of a total tensor product as a monoidal structure

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The isomorphism
`Tot(f^* K ⊗ f^* L) ≅ f^* Tot(K ⊗ L)` for complexes of `O_Y`-modules is the one of the monoidal
structure of `f^*` on complexes. Hence it is compatible with the unitors.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.liftMonoidal`: the monoidal structure of `f^*` on sheaves
  of modules.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIso_eq_tensorator`: the isomorphism is
  the one of the monoidal structure.
* `DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIso_rightUnitor`: the compatibility
  with the right unitors.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry TopologicalSpace
open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Prod

universe u

namespace DCAG.Cohomology.DerivedPullbackTensor

section Coherence

variable (Z : RingedSpace.{u, u})

/-- The category of `O_Z`-modules is abelian. -/
@[instance_reducible] local instance abelianModulesSheafTensor :
    Abelian (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :=
  _root_.SheafOfModules.instAbelian (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)

attribute [local instance] monoidalModules symmetricModules monoidalPreadditiveModules
  monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The monoidal structure of the pullback `f^*` of sheaves of modules. -/
@[instance_reducible] local instance liftMonoidal :
    (DCAG.KFlat.modulePullback f).Monoidal :=
  DCAG.PullbackSheafTensor.monoidal f

/-- The morphism `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B` of the monoidal structure of `f^*` is the canonical
comparison. -/
theorem isComparisonTensorator_sheafTensor : IsComparisonTensorator f := fun _ _ ↦ rfl

/-- The isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)` is the inverse of the one of the monoidal
structure of `f^*` on complexes. -/
theorem pullbackTensorComplexIso_eq_tensorator
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    pullbackTensorComplexIsoOfIsIso f K L =
      (Functor.mapHomologicalComplexTensorator (DCAG.KFlat.modulePullback f) K L).symm :=
  pullbackTensorComplexIsoOfIsIso_eq f (isComparisonTensorator_sheafTensor f) K L

/-- The morphism `f^* K ⊗ f^* O_Y ⟶ f^*(K ⊗ O_Y)` is compatible with the right unitors and the
isomorphism `f^* O_Y ≅ O_X`. -/
theorem pullbackTensorComplexIso_rightUnitor
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (ρ_ ((pullbackComplex f).obj K)).hom =
      (pullbackComplex f).obj K ◁ ε (pullbackComplex f) ≫
        (pullbackTensorComplexIsoOfIsIso f K
            (𝟙_ (CochainComplex
              (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ))).inv ≫
          (pullbackComplex f).map (ρ_ K).hom :=
  pullbackTensorComplexIsoOfIsIso_rightUnitor f (isComparisonTensorator_sheafTensor f) K

end Coherence

end DCAG.Cohomology.DerivedPullbackTensor

end
