/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/NaiveCupProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison

/-!
# Pullback and pushforward of complexes of modules

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The functor `f^*` on complexes of
modules is left adjoint to `f_*`.

## Main definitions

* `DCAG.Cohomology.NaiveCupProductOnRingedSpaces.pushforwardComplex`: the functor `f_*` on
  complexes.
* `DCAG.Cohomology.NaiveCupProductOnRingedSpaces.complexAdjunction`: the adjunction.

## References

* [Stacks Project, Tag 0FP3](https://stacks.math.columbia.edu/tag/0FP3)
* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.NaiveCupProductOnRingedSpaces

universe u

attribute [local instance]
  DCAG.Cohomology.DerivedPullbackTensor.modulePullback_preservesAntidiagonalCoproducts

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback DCAG.KFlat.modulePushforward

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-! ## Pushforward of complexes and the adjunction on complexes -/

/-- The functor `f_*` on complexes of modules, for a morphism `f` of ringed spaces. It is reducible
since it only abbreviates a functor applied in each degree. -/
abbrev pushforwardComplex :
    CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ ⥤
      CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ :=
  (DCAG.KFlat.modulePushforward f).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The functor `f^*` on complexes of modules is left adjoint to `f_*`. -/
def complexAdjunction :
    DCAG.Cohomology.DerivedPullbackTensor.pullbackComplex f ⊣ pushforwardComplex f :=
  Adjunction.mapHomologicalComplexAdjunction
    (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction f) (ComplexShape.up ℤ)

/-- The counit of `f^* ⊣ f_*` on complexes is in each degree the counit on modules. -/
lemma complexAdjunction_counit_app_f
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ)
    (n : ℤ) :
    ((complexAdjunction f).counit.app K).f n =
      (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction f).counit.app (K.X n) :=
  rfl

end DCAG.Cohomology.NaiveCupProductOnRingedSpaces

end
