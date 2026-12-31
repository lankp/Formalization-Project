/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjShifted/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistGlobalSections
public import SchemeTheory.ConstructionsOfSchemes.ProjSheafFunctoriality.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjSheafFunctoriality.Tensor

/-!
# The canonical map `M̃ ⊗ 𝒪(a) → M(a)~` on `Proj(S)`

Let `S` be a commutative ring with a nonnegative grading and let `M` be a `ℤ`-graded `S`-module. For
an integer `a` there is a canonical map `M̃ ⊗ 𝒪(a) → M(a)~` on `Proj(S)` ([Stacks, Tag 01MQ]).

## Main definitions

* `DCAG.AlgebraicGeometry.ProjShifted.moduleTwistMap`: The canonical map `M̃ ⊗ 𝒪(a) → M(a)~` on
  `Proj(S)`, induced by `M ⊗_S S(a) → M(a)` ([Stacks, Tag 01MQ]).

## References

* [Stacks Project, Equation 27.10.0.4, Tag 01MQ](https://stacks.math.columbia.edu/tag/01MQ)
* [Stacks Project, Tag 0AG2](https://stacks.math.columbia.edu/tag/0AG2)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite DirectSum
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.GradedLocalization
open scoped TensorProduct

namespace DCAG.AlgebraicGeometry.ProjShifted

open DCAG.AlgebraicGeometry.ProjSheafFunctoriality
open DCAG.GradedModule (shiftedGrading tensorGrading)

universe u w t

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- The canonical map `M̃ ⊗ 𝒪(a) → M(a)~` on `Proj(S)`, induced by `M ⊗_S S(a) → M(a)` ([Stacks, Tag
01MQ]). -/
noncomputable def moduleTwistMap
    {M : Type u} [AddCommGroup M] [Module S M]
    {τ : Type t} [SetLike τ M] [AddSubgroupClass τ M]
    (𝒨 : ℤ → τ) [SetLike.GradedSMul 𝒮 𝒨] (a : ℤ) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(((AlgebraicGeometry.Proj
      𝒮).toRingedSpace)).presheaf, (((AlgebraicGeometry.Proj
      𝒮).toRingedSpace)).IsSheaf⟩).obj ((associatedModuleSheaf 𝒮 𝒨))).obj ((twistingSheaf 𝒮 a))) ⟶
      associatedModuleSheaf 𝒮 (shiftedGrading 𝒨 a) := by
  letI := tensorGrading_gradedSMul (S := S) 𝒮 𝒨
    (twistGrading (S := S) 𝒮 a)
  exact associatedModuleSheafTensorMap 𝒮 𝒨
      (twistGrading (S := S) 𝒮 a) ≫
    associatedModuleSheafMap 𝒮
      (tensorGrading 𝒨
        (twistGrading (S := S) 𝒮 a))
      (shiftedGrading 𝒨 a)
      (TensorProduct.rid S M).toLinearMap
      (DCAG.GradedModule.rid_mem_shiftedGrading 𝒮 𝒨 a)

add_to_stacks 01MQ moduleTwistMap

end DCAG.AlgebraicGeometry.ProjShifted
