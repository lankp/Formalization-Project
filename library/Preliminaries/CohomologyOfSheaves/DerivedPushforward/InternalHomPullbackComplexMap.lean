/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/InternalHomPullbackComplexMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorMonoidalLift
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness

/-!
# The monoidal closed category of complexes of modules on a ringed space

Let `(Z, O_Z)` be a ringed space. The complexes of `O_Z`-modules form a symmetric monoidal closed
category for the total tensor product. This file provides the instances, for the sheaf of rings
`structureSheafRing Z`.

## Main definitions

* `DCAG.Cohomology.DerivedInternalHomPullback.monoidalComplexSpace`,
  `DCAG.Cohomology.DerivedInternalHomPullback.monoidalClosedComplexSpace`,
  `DCAG.Cohomology.DerivedInternalHomPullback.symmetricComplexSpace`: the instances.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped CategoryTheory.Prod DCAG.Topology.SheafTensorAdditiveOnOpens
open DCAG.Cohomology.DerivedPullbackTensor
namespace DCAG.Cohomology.DerivedInternalHomPullback

universe u

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback

/-! ### The monoidal closed structure on complexes of modules -/

section Seating

variable (Z : RingedSpace.{u, u})

attribute [local instance] DCAG.Cohomology.DerivedPullbackTensor.monoidalModules
  DCAG.Cohomology.DerivedPullbackTensor.symmetricModules
  DCAG.Cohomology.DerivedPullbackTensor.monoidalPreadditiveModules
  DCAG.Cohomology.DerivedPullbackTensor.monoidalClosedModules

/-- The functor `- ⊗ G` on `O_Z`-modules preserves colimits. -/
local instance preservesColimitTensorRightSpace {T : Type*} [Category T]
    (F : T ⥤ AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)
    (N : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :
    PreservesColimit F (CategoryTheory.MonoidalCategory.tensorRight N) :=
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
    (J := Opens.grothendieckTopology Z.carrier) Z.sheaf F N

attribute [local instance] DCAG.Cohomology.DerivedPullbackTensor.hasTensorModules

/-- The left-bracketed triple graded tensor products are good. -/
local instance hasGoodTensor₁₂TensorSpace :
    ∀ A B D : GradedObject ℤ (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z),
      GradedObject.HasGoodTensor₁₂Tensor A B D := fun _ _ _ ↦ inferInstance

/-- The right-bracketed triple graded tensor products are good. -/
local instance hasGoodTensorTensor₂₃Space :
    ∀ A B D : GradedObject ℤ (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z),
      GradedObject.HasGoodTensorTensor₂₃ A B D := fun _ _ _ ↦ inferInstance

/-- A morphism out of a fourfold graded tensor product is determined on the summands. -/
local instance hasTensor₄ObjExtSpace :
    ∀ A B D E : GradedObject ℤ
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z),
      GradedObject.HasTensor₄ObjExt A B D E := fun _ _ _ _ ↦ inferInstance

/-- The total complexes of the tensor double complexes exist. -/
local instance hasMapBifunctorSpace :
    ∀ K L : CochainComplex
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ,
      HomologicalComplex.HasMapBifunctor K L
        (DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} Z.sheaf) (ComplexShape.up ℤ) :=
  fun _ _ ↦ inferInstance

/-- The monoidal structure on the complexes of `O_Z`-modules given by the total tensor product. -/
local instance monoidalComplexSpace :
    MonoidalCategory (CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :=
  DCAG.Cohomology.MonoidalComplexesOfModules.cochainComplexMonoidalCategory
    (J := Opens.grothendieckTopology Z.carrier) Z.sheaf

/-- The category of complexes of `O_Z`-modules is monoidal closed. The internal hom is the internal
Hom complex. -/
local instance monoidalClosedComplexSpace :
    MonoidalClosed (CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :=
  CochainComplex.monoidalClosed
    (A := AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)

/-- The total tensor complex is symmetric, by the Koszul symmetry. -/
local instance symmetricComplexSpace :
    SymmetricCategory (CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :=
  CochainComplex.symmetricCategory
    (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)

end Seating

end DCAG.Cohomology.DerivedInternalHomPullback

end
