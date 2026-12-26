/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Regular sequences in the quotient by the first element

If `r :: rs` is a regular sequence of a commutative ring `Q`, the images of `rs` in $Q/(r)$ form a
regular sequence of that ring.

## Main results

* `RingTheory.Sequence.IsRegular.map_quotient_span_singleton`: the statement.

## Tags

regular sequence
-/

public section

open scoped Pointwise

/-- If `r :: rs` is a regular sequence of a ring `Q`, the images of `rs` form a regular sequence
of the ring $Q/(r)$. -/
theorem RingTheory.Sequence.IsRegular.map_quotient_span_singleton {Q : Type*} [CommRing Q]
    {r : Q} {rs : List Q} (h : RingTheory.Sequence.IsRegular Q (r :: rs)) :
    RingTheory.Sequence.IsRegular (Q ⧸ Ideal.span {r})
      (rs.map (Ideal.Quotient.mk (Ideal.span {r}))) := by
  have h' := ((RingTheory.Sequence.isRegular_cons_iff Q r rs).mp h).2
  have hsub : (r • ⊤ : Submodule Q Q) = Ideal.span {r} := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
  let e : QuotSMulTop r Q ≃+ Q ⧸ Ideal.span {r} := (Submodule.quotEquivOfEq _ _ hsub).toAddEquiv
  refine (e.isRegular_congr (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr
    fun a _ x ↦ ?_))).mp h'
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl
