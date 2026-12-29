/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Data.Finsupp.Basic

/-!
# The parts of a finitely supported function below and above an index

For a linear order `α`, a finitely supported function `f : α →₀ M` is the sum of its part below an
index `a`, its value at `a` and its part above `a`.

## Main results

* `Finsupp.filter_lt_add_single_add_filter_gt`: the decomposition.
* `Finsupp.filter_lt_add_single_add`, `Finsupp.filter_gt_add_single_add`: its uniqueness.
* `Finsupp.induction_on_single_succ_add`: induction on a function `α →₀ ℕ`, raising the value at the
  smallest index.
-/

public section

namespace Finsupp

variable {α M : Type*} [LinearOrder α]

section AddZeroClass

variable [AddZeroClass M]

/-- A value at an index at most `a` does not change the part above `a`. -/
theorem filter_gt_single_add {a b : α} (h : b ≤ a) (m : M) (f : α →₀ M) :
    (single b m + f).filter (a < ·) = f.filter (a < ·) := by
  rw [filter_add, filter_single_of_neg _ h.not_gt, zero_add]

/-- A finitely supported function is the sum of its parts below, at and above an index. -/
theorem filter_lt_add_single_add_filter_gt (f : α →₀ M) (a : α) :
    f.filter (· < a) + single a (f a) + f.filter (a < ·) = f := by
  ext i
  rcases lt_trichotomy i a with h | rfl | h
  · simp [h, h.not_gt, single_eq_of_ne h.ne]
  · simp
  · simp [h, h.not_gt, single_eq_of_ne h.ne']

/-- If `f` is supported below `a` and `g` above `a`, the part of `f + single a m + g` below `a` is
`f`. -/
theorem filter_lt_add_single_add {a : α} {f g : α →₀ M} (hf : ∀ i ∈ f.support, i < a)
    (hg : ∀ i ∈ g.support, a < i) (m : M) : (f + single a m + g).filter (· < a) = f := by
  rw [filter_add, filter_add, filter_single_of_neg (· < a) (lt_irrefl a), add_zero,
    (filter_eq_self_iff _ _).2 fun i hi ↦ hf i (mem_support_iff.2 hi),
    (filter_eq_zero_iff _ _).2 fun i hi ↦ notMem_support_iff.1 fun h ↦ (hg i h).not_gt hi, add_zero]

/-- If `f` is supported below `a` and `g` above `a`, the part of `f + single a m + g` above `a` is
`g`. -/
theorem filter_gt_add_single_add {a : α} {f g : α →₀ M} (hf : ∀ i ∈ f.support, i < a)
    (hg : ∀ i ∈ g.support, a < i) (m : M) : (f + single a m + g).filter (a < ·) = g := by
  rw [filter_add, filter_add, filter_single_of_neg _ (lt_irrefl a), add_zero,
    (filter_eq_self_iff _ _).2 fun i hi ↦ hg i (mem_support_iff.2 hi),
    (filter_eq_zero_iff _ _).2 fun i hi ↦ notMem_support_iff.1 fun h ↦ (hf i h).not_gt hi, zero_add]

end AddZeroClass

/-- Induction on a finitely supported function with values in `ℕ`, raising the value at the smallest
index. -/
@[elab_as_elim]
theorem induction_on_single_succ_add {p : (α →₀ ℕ) → Prop} (f : α →₀ ℕ) (zero : p 0)
    (single_succ_add : ∀ (a : α) (k : ℕ) (f : α →₀ ℕ), (∀ i ∈ f.support, a < i) →
      p (single a k + f) → p (single a (k + 1) + f)) : p f := by
  induction f using induction_on_min with
  | zero => exact zero
  | single_add a k f hf _ ih =>
    clear * - single_succ_add hf ih
    induction k with
    | zero => simpa using ih
    | succ k hk => exact single_succ_add a k f hf hk

end Finsupp
