/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Basic
public import Preliminaries.CommutativeAlgebra.PolynomialGrowth.Basic
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumber

/-!
# Poincaré series and complexity of a module over a local ring

For a local ring $R$ with residue field $k$ and an $R$-module $M$ with Betti numbers
$\beta_n^R(M)$, the Poincaré series is $P^R_M(t) = \sum_n \beta_n^R(M) t^n$, and the complexity
$\operatorname{cx}_R M$ is the least $d$ such that $\beta_n^R(M) \le \beta n^{d-1}$ for some real
$\beta$ and all large $n$.

## Main definitions

* `IsLocalRing.poincareSeries`: the Poincaré series, a power series over `ℤ`.
* `IsLocalRing.complexity`: the complexity, in `ℕ∞`.

## Main results

* `IsLocalRing.complexity_ne_top_iff_hasPolynomialGrowth`: the complexity is finite if and only
  if the Betti numbers have polynomial growth.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, §4.2.

## Tags

Betti number, Poincaré series, complexity
-/

@[expose] public section

universe u

open Filter

namespace IsLocalRing

variable (R : Type u) [CommRing R] [IsLocalRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- The Poincaré series $P^R_M(t) = \sum_n \beta_n^R(M) t^n$ of a module `M` over a local ring
`R`, as a power series with integer coefficients. -/
noncomputable def poincareSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (bettiNumber R M n : ℤ)

/-- The coefficient of $t^n$ in the Poincaré series of `M` is the `n`-th Betti number of `M`. -/
@[simp]
theorem coeff_poincareSeries (n : ℕ) :
    PowerSeries.coeff n (poincareSeries R M) = bettiNumber R M n :=
  PowerSeries.coeff_mk _ _

/-- The complexity $\operatorname{cx}_R M$ of a module `M` over a local ring `R`
([Avr98, §4.2]): the infimum of the $d \in \mathbb N$ for which there is a real number $\beta$
with $\beta_n^R(M) \le \beta n^{d-1}$ for all large $n$; it is `⊤` if there is no such $d$. -/
noncomputable def complexity : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ β : ℝ, ∀ᶠ n : ℕ in atTop,
    (bettiNumber R M n : ℝ) ≤ β * (n : ℝ) ^ ((d : ℤ) - 1)), (d : ℕ∞)

variable {R M} in
/-- A bound $\beta_n^R(M) \le \beta n^{d-1}$ for large $n$ gives one with any larger
exponent. -/
theorem exists_eventually_bettiNumber_le_of_le {d d' : ℕ} (hdd' : d ≤ d')
    (h : ∃ β : ℝ, ∀ᶠ n : ℕ in atTop, (bettiNumber R M n : ℝ) ≤ β * (n : ℝ) ^ ((d : ℤ) - 1)) :
    ∃ β : ℝ, ∀ᶠ n : ℕ in atTop, (bettiNumber R M n : ℝ) ≤ β * (n : ℝ) ^ ((d' : ℤ) - 1) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨max β 0, ?_⟩
  filter_upwards [hβ, eventually_ge_atTop 1] with n hn hn1
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpow : (n : ℝ) ^ ((d : ℤ) - 1) ≤ (n : ℝ) ^ ((d' : ℤ) - 1) :=
    zpow_le_zpow_right₀ h1 (by lia)
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) ^ ((d : ℤ) - 1) := zpow_nonneg (by linarith) _
  calc (bettiNumber R M n : ℝ) ≤ β * (n : ℝ) ^ ((d : ℤ) - 1) := hn
    _ ≤ max β 0 * (n : ℝ) ^ ((d : ℤ) - 1) := mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg
    _ ≤ max β 0 * (n : ℝ) ^ ((d' : ℤ) - 1) := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)

/-- The complexity is at most `d` if and only if $\beta_n^R(M) \le \beta n^{d-1}$ for some real
$\beta$ and all large $n$. -/
theorem complexity_le_iff (d : ℕ) :
    complexity R M ≤ d ↔
      ∃ β : ℝ, ∀ᶠ n : ℕ in atTop, (bettiNumber R M n : ℝ) ≤ β * (n : ℝ) ^ ((d : ℤ) - 1) := by
  constructor
  · intro h
    by_contra hd
    have hlt : ((d + 1 : ℕ) : ℕ∞) ≤ complexity R M := by
      refine le_iInf₂ fun d' hd' ↦ ?_
      by_contra hlt
      have hle : d' ≤ d := Nat.lt_succ_iff.mp (by exact_mod_cast not_le.mp hlt)
      exact hd (exists_eventually_bettiNumber_le_of_le hle hd')
    exact absurd (Nat.cast_le.mp (hlt.trans h)) (by lia)
  · exact fun h ↦ iInf₂_le d h

variable {R M} in
/-- If the complexity of a module is at most `d`, its Betti numbers have polynomial growth. -/
theorem hasPolynomialGrowth_bettiNumber_of_complexity_le {d : ℕ} (hd : complexity R M ≤ d) :
    HasPolynomialGrowth (bettiNumber R M) := by
  obtain ⟨β, hβ⟩ := (complexity_le_iff R M d).mp hd
  obtain ⟨N, hN⟩ := eventually_atTop.mp hβ
  refine HasPolynomialGrowth.of_forall_ge (c := ⌈|β|⌉₊) (d := d) (max N 1) fun n hn ↦ ?_
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 1).trans hn
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ ((d : ℤ) - 1) := zpow_nonneg (by linarith) _
  have hpow : (n : ℝ) ^ ((d : ℤ) - 1) ≤ ((n : ℝ) + 1) ^ d := by
    rw [← zpow_natCast]
    exact (zpow_le_zpow_right₀ h1 (by lia)).trans
      (zpow_le_zpow_left₀ (by lia) (by linarith) (by linarith))
  have key : (bettiNumber R M n : ℝ) ≤ (⌈|β|⌉₊ : ℝ) * ((n : ℝ) + 1) ^ d :=
    calc (bettiNumber R M n : ℝ) ≤ β * (n : ℝ) ^ ((d : ℤ) - 1) :=
          hN n ((le_max_left N 1).trans hn)
      _ ≤ (⌈|β|⌉₊ : ℝ) * (n : ℝ) ^ ((d : ℤ) - 1) :=
          mul_le_mul_of_nonneg_right ((le_abs_self β).trans (Nat.le_ceil _)) h0
      _ ≤ (⌈|β|⌉₊ : ℝ) * ((n : ℝ) + 1) ^ d :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  exact_mod_cast key

variable {R M} in
/-- A bound $\beta_n^R(M) \le c (n + 1)^d$ for all $n$ gives complexity at most $d + 1$. -/
theorem complexity_le_of_forall_bettiNumber_le {c d : ℕ}
    (h : ∀ n, bettiNumber R M n ≤ c * (n + 1) ^ d) : complexity R M ≤ (d + 1 : ℕ) := by
  refine (complexity_le_iff R M (d + 1)).mpr ⟨c * 2 ^ d, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : (n : ℝ) ^ (((d + 1 : ℕ) : ℤ) - 1) = (n : ℝ) ^ d := by
    rw [← zpow_natCast]
    congr 1
    lia
  have hpow : ((n : ℝ) + 1) ^ d ≤ 2 ^ d * (n : ℝ) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) d
  have key : (bettiNumber R M n : ℝ) ≤ (c : ℝ) * ((n : ℝ) + 1) ^ d := by exact_mod_cast h n
  rw [hexp, mul_assoc]
  exact key.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))

/-- The complexity of a module is finite if and only if its Betti numbers have polynomial
growth. -/
theorem complexity_ne_top_iff_hasPolynomialGrowth :
    complexity R M ≠ ⊤ ↔ HasPolynomialGrowth (bettiNumber R M) := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp h
    exact hasPolynomialGrowth_bettiNumber_of_complexity_le hd.ge
  · rintro ⟨c, d, h⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top (d + 1))
      (complexity_le_of_forall_bettiNumber_le h)

end IsLocalRing
