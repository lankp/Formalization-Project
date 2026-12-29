/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The coefficients of $(1 + t)^m / (1 - t)^{c+1}$

A power series $P$ over $\mathbb Z$ with $P(t)\,(1 - t)^{c+1} = (1 + t)^m$ has coefficients
$\sum_i \binom{m}{i}\binom{n-i+c}{c}$.

## Main results

* `PowerSeries.mul_one_sub_pow_eq_of_mul_one_sub_sq_pow_eq`: from
  $P(t)\,(1 - t^2)^c = (1 + t)^d$ to $P(t)\,(1 - t)^c = (1 + t)^{d-c}$.
* `PowerSeries.coeff_of_mul_one_sub_pow_succ_eq`: the coefficients.

## Tags

power series, binomial coefficient
-/

public section

namespace PowerSeries

/-- The coefficients of $P\,(1 - t^2)$ are $p_n - p_{n-2}$. -/
theorem coeff_mul_one_sub_X_sq (P : PowerSeries ℤ) (n : ℕ) :
    coeff n (P * (1 - X ^ 2)) = coeff n P - if 2 ≤ n then coeff (n - 2) P else 0 := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow']

/-- If $P(t)\,(1 - t^2)^c = (1 + t)^d$ in $\mathbb Z[[t]]$ with $c \le d$, then
$P(t)\,(1 - t)^c = (1 + t)^{d-c}$. -/
theorem mul_one_sub_pow_eq_of_mul_one_sub_sq_pow_eq (P : PowerSeries ℤ) {c d : ℕ}
    (hcd : c ≤ d) (h : P * (1 - X ^ 2) ^ c = (1 + X) ^ d) :
    P * (1 - X) ^ c = (1 + X) ^ (d - c) := by
  have hne : ((1 : PowerSeries ℤ) + X) ^ c ≠ 0 :=
    pow_ne_zero c fun h0 ↦ by simpa using congrArg (coeff 0) h0
  refine mul_right_cancel₀ hne ?_
  rw [mul_assoc, ← mul_pow, ← pow_add, Nat.sub_add_cancel hcd, ← h]
  congr 2
  ring

/-- The coefficients of $(1 + t)^e$ are the binomial coefficients. -/
theorem coeff_one_add_X_pow (R : Type*) [CommSemiring R] (e i : ℕ) :
    coeff i ((1 + X : PowerSeries R) ^ e) = (e.choose i : R) := by
  have : ((1 + X : PowerSeries R) ^ e) =
      ((1 + Polynomial.X : Polynomial R) ^ e : Polynomial R) := by
    simp
  rw [this, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- If $P(t)\,(1 - t)^{c+1} = (1 + t)^m$ in $\mathbb Z[[t]]$, the coefficient of $t^n$ in $P$ is
$\sum_{i} \binom{m}{i}\binom{n-i+c}{c}$, the sum over $0 \le i \le \min(m, n)$. -/
theorem coeff_of_mul_one_sub_pow_succ_eq (P : PowerSeries ℤ) (c m n : ℕ)
    (h : P * (1 - X) ^ (c + 1) = (1 + X) ^ m) :
    coeff n P =
      ∑ i ∈ Finset.range (min m n + 1), (m.choose i * (n - i + c).choose c : ℤ) := by
  have hP : P = (1 + X) ^ m * mk fun j ↦ (((c + j).choose c : ℕ) : ℤ) := by
    rw [← mk_one_pow_eq_mk_choose_add, ← h, mul_assoc, ← mul_pow, mul_comm (1 - X),
      mk_one_mul_one_sub_eq_one, one_pow, mul_one]
  rw [hP, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i ((1 + X : PowerSeries ℤ) ^ m) *
      coeff j (mk fun j ↦ (((c + j).choose c : ℕ) : ℤ)))]
  have hsub : Finset.range (min m n + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_subset_range.mpr (by lia)
  rw [← Finset.sum_subset hsub fun i hin hi ↦ ?_]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [coeff_one_add_X_pow, add_comm]
  · have him : m < i := by
      simp only [Finset.mem_range] at hi hin
      lia
    simp [coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt him]

end PowerSeries
