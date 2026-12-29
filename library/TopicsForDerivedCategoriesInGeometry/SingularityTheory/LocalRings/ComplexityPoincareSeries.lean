/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Data.Nat.Choose.Bounds
public import Preliminaries.Combinatorics.AddChoose
public import Preliminaries.CommutativeAlgebra.PowerSeries.OneSubPow
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.Complexity

/-!
# Betti numbers and complexity from a rational Poincaré series

For a module $M$ over a local ring $R$ with $P^R_M(t)\,(1 - t)^{c+1} = (1 + t)^m$, the Betti
numbers are $\beta_n^R(M) = \sum_i \binom{m}{i}\binom{n-i+c}{c}$ and the complexity is $c + 1$.

## Main results

* `IsLocalRing.bettiNumber_eq_sum_of_poincareSeries_mul_one_sub_pow_succ_eq`: the Betti numbers.
* `IsLocalRing.complexity_eq_succ_of_poincareSeries_mul_one_sub_pow_succ_eq`,
  `IsLocalRing.complexity_eq_zero_of_poincareSeries_eq`: the complexity.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, §4.2 and Remark 8.1.1.

## Tags

Betti number, complexity, Poincaré series
-/

public section

universe u

open Filter

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- If $P^R_M(t)\,(1 - t)^{c+1} = (1 + t)^m$, then
$\beta_n^R(M) = \sum_i \binom{m}{i}\binom{n-i+c}{c}$, the sum over $0 \le i \le \min(m, n)$. -/
theorem bettiNumber_eq_sum_of_poincareSeries_mul_one_sub_pow_succ_eq {c m : ℕ}
    (h : poincareSeries R M * (1 - PowerSeries.X) ^ (c + 1) = (1 + PowerSeries.X) ^ m) (n : ℕ) :
    bettiNumber R M n =
      ∑ i ∈ Finset.range (min m n + 1), m.choose i * (n - i + c).choose c := by
  have := PowerSeries.coeff_of_mul_one_sub_pow_succ_eq _ c m n h
  rw [coeff_poincareSeries] at this
  exact_mod_cast this

/-- A module whose Poincaré series is $(1 + t)^m$ has complexity `0`. -/
theorem complexity_eq_zero_of_poincareSeries_eq {m : ℕ}
    (h : poincareSeries R M = (1 + PowerSeries.X) ^ m) : complexity R M = 0 := by
  refine le_antisymm ((complexity_le_iff R M 0).mpr ⟨0, ?_⟩) zero_le
  filter_upwards [eventually_gt_atTop m] with n hn
  have := congrArg (PowerSeries.coeff n) h
  rw [coeff_poincareSeries, PowerSeries.coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt hn] at this
  have h0 : bettiNumber R M n = 0 := by exact_mod_cast this
  simp [h0]

private theorem bettiNumber_le_two_pow_mul {c m : ℕ}
    (h : poincareSeries R M * (1 - PowerSeries.X) ^ (c + 1) = (1 + PowerSeries.X) ^ m) (n : ℕ) :
    bettiNumber R M n ≤ 2 ^ m * (n + 1) ^ c := by
  rw [bettiNumber_eq_sum_of_poincareSeries_mul_one_sub_pow_succ_eq h n]
  calc ∑ i ∈ Finset.range (min m n + 1), m.choose i * (n - i + c).choose c
      ≤ ∑ i ∈ Finset.range (m + 1), m.choose i * (n + 1) ^ c :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by lia))
          (fun _ _ _ ↦ Nat.zero_le _) |>.trans' <| Finset.sum_le_sum fun i _ ↦
            Nat.mul_le_mul_left _ <| (Nat.choose_add_le_add_one_pow _ c).trans <|
              Nat.pow_le_pow_left (by lia) c
    _ = 2 ^ m * (n + 1) ^ c := by rw [← Finset.sum_mul, Nat.sum_range_choose]

private theorem pow_le_factorial_mul_bettiNumber {c m : ℕ}
    (h : poincareSeries R M * (1 - PowerSeries.X) ^ (c + 1) = (1 + PowerSeries.X) ^ m) (n : ℕ) :
    n ^ c ≤ c.factorial * bettiNumber R M n := by
  refine (Nat.pow_le_factorial_mul_add_choose n c).trans (Nat.mul_le_mul_left _ ?_)
  rw [bettiNumber_eq_sum_of_poincareSeries_mul_one_sub_pow_succ_eq h n]
  exact (by simp : (n + c).choose c = m.choose 0 * (n - 0 + c).choose c).trans_le
    (Finset.single_le_sum (f := fun i ↦ m.choose i * (n - i + c).choose c)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by lia)))

/-- A module with $P^R_M(t)\,(1 - t)^{c+1} = (1 + t)^m$ has complexity $c + 1$. -/
theorem complexity_eq_succ_of_poincareSeries_mul_one_sub_pow_succ_eq {c m : ℕ}
    (h : poincareSeries R M * (1 - PowerSeries.X) ^ (c + 1) = (1 + PowerSeries.X) ^ m) :
    complexity R M = (c + 1 : ℕ) := by
  refine le_antisymm
    (complexity_le_of_forall_bettiNumber_le (c := 2 ^ m) (bettiNumber_le_two_pow_mul h)) ?_
  by_contra hlt
  have hle : complexity R M ≤ c := by
    rw [Nat.cast_add, Nat.cast_one] at hlt
    exact (ENat.lt_add_one_iff (ENat.natCast_ne_top c)).mp (not_le.mp hlt)
  obtain ⟨β, hβ'⟩ := (complexity_le_iff R M c).mp hle
  obtain ⟨n, hn, hn1, hnβ⟩ := (hβ'.and ((eventually_ge_atTop 1).and
    (eventually_gt_atTop ⌈(c.factorial : ℝ) * β⌉₊))).exists
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlow := pow_le_factorial_mul_bettiNumber h n
  have hreal : (n : ℝ) ^ c ≤ c.factorial * (β * (n : ℝ) ^ ((c : ℤ) - 1)) :=
    (by exact_mod_cast hlow : (n : ℝ) ^ c ≤ c.factorial * (bettiNumber R M n : ℝ)).trans
      (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))
  have hsplit : (n : ℝ) ^ c = (n : ℝ) ^ ((c : ℤ) - 1) * n := by
    rw [← zpow_add_one₀ hpos.ne', sub_add_cancel, zpow_natCast]
  have hfin : (n : ℝ) ≤ c.factorial * β := by
    rw [hsplit, ← mul_assoc, mul_comm (_ * β)] at hreal
    exact le_of_mul_le_mul_left hreal (zpow_pos hpos _)
  exact absurd (Nat.lt_of_ceil_lt hnβ) (not_lt.mpr hfin)

end IsLocalRing
