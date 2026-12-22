/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.Order.PolynomialGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Polynomial growth with real constants

A sequence of natural numbers has polynomial growth, in the sense of `HasPolynomialGrowth`, if
and only if it is bounded by $c (n+1)^d$ for some nonnegative real constants $c$ and $d$.

## Main results

* `hasPolynomialGrowth_iff_real`: nonnegative real constants give the same notion.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, §2.4.

## Tags

polynomial growth
-/

/-- Polynomial growth with nonnegative real constants, as in [Lan26l, §2.4] ("there are
constants $c,d\geq 0$ such that $a_n\leq c(n+1)^d$ for all $n\geq 0$"), is polynomial growth
with natural constants. -/
theorem hasPolynomialGrowth_iff_real (a : ℕ → ℕ) :
    HasPolynomialGrowth a ↔
      ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∀ n : ℕ, (a n : ℝ) ≤ c * ((n : ℝ) + 1) ^ d := by
  constructor
  · rintro ⟨c, d, h⟩
    refine ⟨c, d, Nat.cast_nonneg c, Nat.cast_nonneg d, fun n ↦ ?_⟩
    rw [Real.rpow_natCast]
    exact_mod_cast h n
  · rintro ⟨c, d, hc, -, h⟩
    refine ⟨⌈c⌉₊, ⌈d⌉₊, fun n ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : ((n : ℝ) + 1) ^ d ≤ ((n : ℝ) + 1) ^ ⌈d⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil d)
    have key : (a n : ℝ) ≤ (⌈c⌉₊ : ℝ) * ((n : ℝ) + 1) ^ ⌈d⌉₊ :=
      (h n).trans (mul_le_mul (Nat.le_ceil c) hpow (Real.rpow_nonneg (by linarith) d)
        (Nat.cast_nonneg _))
    exact_mod_cast key
