/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Partial sums and contractions of tuples

## Main results

* `Fin.sum_filter_lt_succ`, `Fin.sum_filter_le_succ`: partial sums of a tuple, by its head and tail.
* `Fin.tail_contractNth_zero`, `Fin.tail_contractNth_succ`: the tail of a contracted tuple.

## Tags

tuple, partial sum, contraction
-/

public section

namespace Fin

/-- A sum over the elements smaller than `r + 1`. -/
theorem sum_filter_lt_succ {M : Type*} [AddCommMonoid M] {p : ℕ} (f : Fin (p + 1) → M)
    (r : Fin p) : ∑ s with s < r.succ, f s = f 0 + ∑ s with s < r, f s.succ := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, ite_eq_left (Fin.succ_pos r)]
  simp only [Fin.succ_lt_succ_iff]

/-- A sum over the elements at most `r + 1`. -/
theorem sum_filter_le_succ {M : Type*} [AddCommMonoid M] {p : ℕ} (f : Fin (p + 1) → M)
    (r : Fin p) : ∑ s with s ≤ r.succ, f s = f 0 + ∑ s with s ≤ r, f s.succ := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, ite_eq_left (Fin.zero_le _)]
  simp only [Fin.succ_le_succ_iff]

/-- The tail of a tuple with the first two entries contracted. -/
theorem tail_contractNth_zero {α : Type*} {p : ℕ} (op : α → α → α)
    (g : Fin (p + 2) → α) : Fin.tail (Fin.contractNth 0 op g) = Fin.tail (Fin.tail g) :=
  funext fun k ↦ Fin.contractNth_apply_of_gt _ _ _ _ (by simp)

/-- The tail of a tuple with two later entries contracted. -/
theorem tail_contractNth_succ {α : Type*} {p : ℕ} (op : α → α → α)
    (g : Fin (p + 2) → α) (j : Fin (p + 1)) :
    Fin.tail (Fin.contractNth j.succ op g) = Fin.contractNth j op (Fin.tail g) := by
  refine funext fun k ↦ ?_
  simp only [Fin.tail, Fin.contractNth, Fin.val_succ, Nat.succ_lt_succ_iff, Nat.succ_inj,
    Fin.succ_castSucc]

end Fin
