/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HomogeneousLocalization/AwayFlatOverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The base ring of a graded ring

## Main definitions

* `GradedRing.toGradeZero`: for a graded ring `A` and a ring map `R → A` with image in degree `0`,
  the ring map from `R` to the part of degree `0`.

## References

* [Stacks Project, Tag 0D4C](https://stacks.math.columbia.edu/tag/0D4C)
* [Stacks Project, Tag 05UT](https://stacks.math.columbia.edu/tag/05UT)
-/

@[expose] public noncomputable section

universe u v w

namespace GradedRing

variable {ι : Type u} {R : Type v} {A : Type w} {σ : Type*} [CommRing R] [CommRing A]
  [Algebra R A] [SetLike σ A] [AddSubgroupClass σ A] [AddCommMonoid ι] [DecidableEq ι]
  (𝒜 : ι → σ) [GradedRing 𝒜] (h0 : ∀ r : R, algebraMap R A r ∈ 𝒜 0)

/-- The structure map of the base ring with values in the degree-zero part. -/
def toGradeZero : R →+* 𝒜 0 where
  toFun r := ⟨algebraMap R A r, h0 r⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The degree-zero corestriction of the structure map is the structure map. -/
@[simp]
theorem coe_toGradeZero_apply (r : R) :
    (toGradeZero 𝒜 h0 r : A) = algebraMap R A r := rfl

end GradedRing
