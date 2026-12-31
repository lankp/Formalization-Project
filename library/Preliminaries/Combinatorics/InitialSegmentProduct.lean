/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Products over initial segments of `Fin (n + 1)`

A product over the indices below, or up to, `j.succ` in `Fin (n + 1)` is the factor of index `0`
times the product over the indices below, or up to, `j` of the shifted factors.

## Main results

* `Fin.Iic_zero`: the initial segment up to `0`.
* `Fin.prod_Iio_succ` and its additive form: products and sums over `Finset.Iio j.succ`.
* `Fin.prod_Iic_succ` and its additive form: products and sums over `Finset.Iic j.succ`.

## Tags

finite product, finite sum, initial segment
-/

public section

namespace Fin

/-- The initial segment of `Fin (n + 1)` up to `0` is `{0}`. -/
@[simp]
theorem Iic_zero (n : ℕ) : Finset.Iic (0 : Fin (n + 1)) = {0} :=
  Finset.Iic_bot

variable {M : Type*} [CommMonoid M] {n : ℕ}

/-- A product over the indices below `j + 1` is the factor of index `0` times the product over
the indices below `j` of the shifted factors. -/
@[to_additive /-- A sum over the indices below `j + 1` is the term of index `0` plus the sum over
the indices below `j` of the shifted terms. -/]
theorem prod_Iio_succ (f : Fin (n + 1) → M) (j : Fin n) :
    ∏ i ∈ Finset.Iio j.succ, f i = f 0 * ∏ i ∈ Finset.Iio j, f i.succ := by
  simp only [← Finset.filter_gt_eq_Iio, Finset.prod_filter, Fin.prod_univ_succ,
    Fin.succ_lt_succ_iff, Fin.succ_pos, ite_true]

/-- A product over the indices up to `j + 1` is the factor of index `0` times the product over
the indices up to `j` of the shifted factors. -/
@[to_additive /-- A sum over the indices up to `j + 1` is the term of index `0` plus the sum over
the indices up to `j` of the shifted terms. -/]
theorem prod_Iic_succ (f : Fin (n + 1) → M) (j : Fin n) :
    ∏ i ∈ Finset.Iic j.succ, f i = f 0 * ∏ i ∈ Finset.Iic j, f i.succ := by
  simp only [← Finset.filter_ge_eq_Iic, Finset.prod_filter, Fin.prod_univ_succ,
    Fin.succ_le_succ_iff, Fin.zero_le, ite_true]

end Fin
