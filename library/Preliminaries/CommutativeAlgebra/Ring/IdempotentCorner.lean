/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedIdempotents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.Idempotents

/-!
# The corner of an idempotent of a commutative ring

## Main results

* `IsIdempotentElem.mul_mul_eq`: $e(st) = (es)(et)$.
* `IsIdempotentElem.mem_corner_iff_mul_left`: $r$ lies in the corner of $e$ if and only if $er = r$.
-/

public section

namespace IsIdempotentElem

variable {R : Type*} [CommRing R] {e : R}

/-- $e(st) = (es)(et)$ for an idempotent $e$. -/
theorem mul_mul_eq (he : IsIdempotentElem e) (s t : R) : e * (s * t) = e * s * (e * t) := by
  rw [mul_mul_mul_comm, he.eq]

/-- An element $r$ lies in the corner of an idempotent $e$ if and only if $er = r$. -/
theorem mem_corner_iff_mul_left (he : IsIdempotentElem e) {r : R} :
    r ∈ Subsemigroup.corner e ↔ e * r = r :=
  Subsemigroup.mem_corner_iff_mul_left he (Semigroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _)

end IsIdempotentElem

end
