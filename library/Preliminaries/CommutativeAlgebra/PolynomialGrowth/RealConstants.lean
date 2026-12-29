/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Preliminaries.CommutativeAlgebra.PolynomialGrowth.Basic

/-!
# Polynomial growth with real constants

A sequence of natural numbers has polynomial growth, in the sense of `HasPolynomialGrowth`, if
and only if it is bounded by $c (n+1)^d$ for some nonnegative real constants $c$ and $d$.

## Main results

* `hasPolynomialGrowth_iff_real`: nonnegative real constants give the same notion.
* `HasPolynomialGrowth.of_isBigO`: a sequence that is $O(n^N)$ has polynomial growth.
* `HasPolynomialGrowth.of_isBigO_even_odd`: a sequence bounded by a finite sum of shifts of
  functions that are $O(m^N)$ on the even and on the odd integers has polynomial growth.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, §2.4.

## Tags

polynomial growth
-/

public section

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

open Filter Asymptotics

/-- A sequence of natural numbers that is $O(n^N)$ has polynomial growth. -/
theorem HasPolynomialGrowth.of_isBigO {a : ℕ → ℕ} {N : ℕ}
    (h : (fun n : ℕ ↦ (a n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ N) : HasPolynomialGrowth a := by
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hc
  refine HasPolynomialGrowth.of_forall_ge (c := ⌈c⌉₊) (d := N) n₀ fun n hn ↦ ?_
  have h1 := hn₀ n hn
  rw [Real.norm_natCast, norm_pow, Real.norm_natCast] at h1
  have h2 : (a n : ℝ) ≤ ⌈c⌉₊ * ((n : ℝ) + 1) ^ N :=
    h1.trans (mul_le_mul (Nat.le_ceil c) (pow_le_pow_left₀ n.cast_nonneg (by linarith) N)
      (by positivity) (by positivity))
  exact_mod_cast h2

/-- Let `b : ℤ → ℕ` be such that `m ↦ b (2 * m)` and `m ↦ b (2 * m + 1)` are $O(m^N)$.  Then
`n ↦ b (n - p)` is $O(n^N)$ for every `p`. -/
theorem isBigO_comp_sub_of_even_odd {b : ℤ → ℕ} {N : ℕ}
    (hb : ∀ e ∈ ({0, 1} : Set ℤ),
      (fun m : ℕ ↦ (b (2 * m + e) : ℝ)) =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ N) (p : ℕ) :
    (fun n : ℕ ↦ (b (n - p) : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ N := by
  obtain ⟨c₀, h₀⟩ := (hb 0 (by simp)).bound
  obtain ⟨c₁, h₁⟩ := (hb 1 (by simp)).bound
  obtain ⟨m₀, h₀⟩ := eventually_atTop.1 h₀
  obtain ⟨m₁, h₁⟩ := eventually_atTop.1 h₁
  refine IsBigO.of_bound (max (max c₀ c₁) 0)
    (eventually_atTop.2 ⟨2 * (m₀ + m₁) + p + 1, fun n hn ↦ ?_⟩)
  obtain ⟨m, hm | hm⟩ : ∃ m : ℕ, (n : ℤ) - p = 2 * m + 0 ∨ (n : ℤ) - p = 2 * m + 1 :=
    ⟨(n - p) / 2, by lia⟩
  · rw [hm]
    refine (h₀ m (by lia)).trans (mul_le_mul (by simp) ?_ (norm_nonneg _) (le_max_right _ _))
    simp only [norm_pow, Real.norm_natCast]
    exact pow_le_pow_left₀ m.cast_nonneg (by exact_mod_cast (by lia : m ≤ n)) N
  · rw [hm]
    refine (h₁ m (by lia)).trans (mul_le_mul (by simp) ?_ (norm_nonneg _) (le_max_right _ _))
    simp only [norm_pow, Real.norm_natCast]
    exact pow_le_pow_left₀ m.cast_nonneg (by exact_mod_cast (by lia : m ≤ n)) N

/-- Let `b 0, …, b d : ℤ → ℕ` be such that `m ↦ b p (2 * m)` and `m ↦ b p (2 * m + 1)` are $O(m^N)$
for every `p ≤ d`.  A sequence `a` with $a_n \le \sum_{p \le d} b_p(n - p)$ for all large `n` has
polynomial growth. -/
theorem HasPolynomialGrowth.of_isBigO_even_odd (a : ℕ → ℕ) (b : ℕ → ℤ → ℕ) (d N : ℕ)
    (hb : ∀ p ≤ d, ∀ e ∈ ({0, 1} : Set ℤ),
      (fun m : ℕ ↦ (b p (2 * m + e) : ℝ)) =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ N)
    (hab : ∀ᶠ n : ℕ in atTop, a n ≤ ∑ p ∈ Finset.range (d + 1), b p (n - p)) :
    HasPolynomialGrowth a := by
  refine HasPolynomialGrowth.of_isBigO (N := N) (IsBigO.trans ?_
    (IsBigO.sum (s := Finset.range (d + 1)) (A := fun (p n : ℕ) ↦ (b p (n - p) : ℝ))
      fun p hp ↦ isBigO_comp_sub_of_even_odd
        (hb p (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp))) p))
  refine IsBigO.of_bound 1 (hab.mono fun n hn ↦ ?_)
  rw [one_mul, Real.norm_natCast, Finset.sum_apply]
  refine le_trans ?_ (le_abs_self _)
  exact_mod_cast hn
