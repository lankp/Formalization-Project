/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HomogeneousLocalization/AwayFlatOverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.CommutativeAlgebra.Flat.DirectLimit
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.AwayDirectLimit
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra

/-!
# Flatness of the degree-zero localization over a base ring that need not be the degree-zero part

Let `A` be a commutative ring graded by a `SetLike` family `𝒜 : ι → σ`, and let `R` be a base ring
mapping to `A` so that the image of `R` is homogeneous of degree zero. Every graded piece `𝒜 i` is
then an `R`-submodule of `A`, and `HomogeneousLocalization.Away 𝒜 a` is an `R`-algebra through
`R → 𝒜 0 → Away 𝒜 a`. The main result is that this `R`-algebra is flat as soon as the graded
pieces of degree a large multiple of `deg a` are flat `R`-modules.

## Main definitions

* `GradedRing.toSubmodules` promotes a `SetLike` grading to a grading by `R`-submodules.
* `GradedRing.toGradeZero` is the structure map of the base ring, read as a ring homomorphism to
  the degree-zero part.
* `GradedRing.toSubmodulesHom` and `GradedRing.ofSubmodulesHom` are the identity of `A`, read as
  graded ring homomorphisms between the two gradings.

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

/-- **The structure map of the base ring, read as a map to the degree-zero part.** -/
public def toGradeZero : R →+* 𝒜 0 where
  toFun r := ⟨algebraMap R A r, h0 r⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The degree-zero corestriction of the structure map is the structure map. -/
@[simp]
public theorem coe_toGradeZero_apply (r : R) :
    (toGradeZero 𝒜 h0 r : A) = algebraMap R A r := rfl

end GradedRing

end
