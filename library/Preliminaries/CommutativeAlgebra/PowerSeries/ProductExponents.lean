/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Preliminaries.Tags.Attribute

/-!
# The exponents of a power series in its product decomposition

Every power series $P(t)=1+\sum_{j\ge1}b_jt^j$ with integral coefficients is a product
$$P(t)=\prod_{i\ge1}\frac{(1+t^{2i-1})^{e_{2i-1}}}{(1-t^{2i})^{e_{2i}}}$$
with uniquely defined integers $e_n$; the product converges in the `(t)`-adic topology.

## Main definitions

* `PowerSeries.productFactor n`: the factor $1+t^n$ for odd `n`, and $(1-t^n)^{-1}$ for even `n`.
* `PowerSeries.partialProduct e n`: the product of the powers $p_h(t)^{e_h}$ for $1\le h\le n$.
* `PowerSeries.productExponent P n`: the exponent $e_n$ of `P`.

## Main results

* `PowerSeries.existsUnique_forall_X_pow_dvd_sub_partialProduct`: the decomposition and its
  uniqueness.
* `PowerSeries.coeff_partialProduct_mul_one_sub_X_nonneg`: the product contains the factor
  $1/(1-t)$, if the exponents are non-negative and $e_1,e_2>0$.

## Implementation notes

The convergence of the product to `P` is expressed by the congruences of `P` and the partial
products $\prod_{h\le n}$ modulo $t^{n+1}$, for all `n`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Remark 7.1.1.

## Tags

power series, product decomposition
-/

@[expose] public section

open Finset

namespace PowerSeries

/-- The factor $1+t^n$ for odd `n`, and $(1-t^n)^{-1}$ for even $n>0$, a unit of
$\mathbb Z[[t]]$; for `n = 0` it is `1`.  In one formula it is $(1-(-t)^n)^{(-1)^{n+1}}$ for `n > 0`
([Avr98, Remark 7.1.1]). -/
noncomputable def productFactor (n : ℕ) : ℤ⟦X⟧ˣ :=
  if h : n = 0 then 1
  else
    have : IsUnit (1 - (-X : ℤ⟦X⟧) ^ n) := by
      rw [isUnit_iff_constantCoeff]
      simp [h]
    if Odd n then this.unit else this.unit⁻¹

variable {n : ℕ}

/-- For odd `n`, the factor is $1+t^n$. -/
theorem coe_productFactor_of_odd (hn : Odd n) : (productFactor n : ℤ⟦X⟧) = 1 + X ^ n := by
  have : n ≠ 0 := by rintro rfl; simp at hn
  simp [productFactor, this, hn, hn.neg_pow]

/-- For even $n>0$, the factor is the inverse of $1-t^n$. -/
theorem productFactor_mul_one_sub_of_even (hn : Even n) (h0 : n ≠ 0) :
    (productFactor n : ℤ⟦X⟧) * (1 - X ^ n) = 1 := by
  have : ¬ Odd n := Nat.not_odd_iff_even.2 hn
  have h : (1 - X ^ n : ℤ⟦X⟧) = 1 - (-X) ^ n := by rw [hn.neg_pow]
  simp only [productFactor, h0, this, dite_false, ite_false]
  rw [h]
  exact IsUnit.val_inv_mul _

/-- The factor $p_n$ is $1+t^n$ modulo $t^{n+1}$. -/
theorem X_pow_succ_dvd_productFactor_sub (h0 : n ≠ 0) :
    (X : ℤ⟦X⟧) ^ (n + 1) ∣ (productFactor n : ℤ⟦X⟧) - (1 + X ^ n) := by
  rcases Nat.even_or_odd n with hn | hn
  · have h := productFactor_mul_one_sub_of_even hn h0
    have : (productFactor n).val - (1 + X ^ n) =
        (X : ℤ⟦X⟧) ^ (2 * n) * (productFactor n).val := by
      linear_combination (1 + X ^ n : ℤ⟦X⟧) * h
    rw [this]
    exact (pow_dvd_pow (X : ℤ⟦X⟧) (by lia)).mul_right _
  · rw [coe_productFactor_of_odd hn, sub_self]
    exact dvd_zero _

/-- The coefficient of $t^m$ in $p_n$ is `1` if `n` divides `m`, and $m\le n$ for odd `n`; otherwise
it is `0`. -/
theorem coeff_productFactor (h0 : n ≠ 0) (m : ℕ) :
    coeff m (productFactor n).val = if n ∣ m ∧ (Odd n → m ≤ n) then 1 else 0 := by
  rcases Nat.even_or_odd n with hn | hn
  · have h : (mk fun m ↦ if n ∣ m then (1 : ℤ) else 0) * (1 - X ^ n) = 1 := by
      ext m
      rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_one]
      by_cases hm : n ≤ m
      · have : m ≠ 0 := by lia
        simp [hm, this, Nat.dvd_sub_iff_left hm dvd_rfl]
      · rcases eq_or_ne m 0 with rfl | hm0
        · simp [h0]
        · simp [hm, hm0, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm0) (not_le.1 hm)]
    have : (productFactor n).val = mk fun m ↦ if n ∣ m then (1 : ℤ) else 0 := by
      linear_combination (-(productFactor n).val) * h +
        (mk fun m ↦ if n ∣ m then (1 : ℤ) else 0) * productFactor_mul_one_sub_of_even hn h0
    simp [this, Nat.not_odd_iff_even.2 hn]
  · rw [coe_productFactor_of_odd hn, map_add, coeff_one, coeff_X_pow]
    have : (n ∣ m ∧ (Odd n → m ≤ n)) ↔ m = 0 ∨ m = n := by
      refine ⟨fun ⟨h, h'⟩ ↦ ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos m with hm | hm
        exacts [.inl hm, .inr (le_antisymm (h' hn) (Nat.le_of_dvd hm h))]
      · rintro (rfl | rfl) <;> simp
    simp only [this]
    split_ifs with h1 h2 h3 <;> simp_all

/-- **The binomial expansion**: $(1+y)^e=\sum_k\binom eky^k$ for a power series `y` without constant
term and every integer `e`. -/
theorem coe_zpow_eq_subst_binomialSeries (u : ℤ⟦X⟧ˣ) (hu : constantCoeff u.val = 1) (e : ℤ) :
    ((u ^ e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = (binomialSeries ℤ e).subst (u.val - 1) := by
  have hs : HasSubst (u.val - 1) := HasSubst.of_constantCoeff_zero' (by simp [hu])
  have h1 : (binomialSeries ℤ (1 : ℤ)).subst (u.val - 1) = u.val := by
    have h := binomialSeries_nat (R := ℤ) (A := ℤ) 1
    rw [Nat.cast_one, pow_one] at h
    rw [h, ← coe_substAlgHom hs, map_add, map_one, coe_substAlgHom, subst_X hs, add_sub_cancel]
  have hstep (e : ℤ) : (binomialSeries ℤ (e + 1)).subst (u.val - 1) =
      (binomialSeries ℤ e).subst (u.val - 1) * u.val := by
    rw [binomialSeries_add, subst_mul hs, h1]
  induction e using Int.induction_on with
  | zero => rw [zpow_zero, binomialSeries_zero, ← coe_substAlgHom hs, map_one, Units.val_one]
  | succ e ih => rw [hstep, ← ih, zpow_add_one, Units.val_mul]
  | pred e ih =>
    refine u.isUnit.mul_left_injective ?_
    change _ * u.val = _ * u.val
    rw [← hstep, ← Units.val_mul, ← zpow_add_one, sub_add_cancel, ih]

/-- The first two terms of the binomial expansion: $(1+y)^e\equiv1+ey$ modulo $y^2$. -/
theorem sq_dvd_coe_zpow_sub (u : ℤ⟦X⟧ˣ) (hu : constantCoeff u.val = 1) (e : ℤ) :
    (u.val - 1) ^ 2 ∣ ((u ^ e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) - (1 + e • (u.val - 1)) := by
  have hs : HasSubst (u.val - 1) := HasSubst.of_constantCoeff_zero' (by simp [hu])
  have h : (X : ℤ⟦X⟧) ^ 2 ∣ binomialSeries ℤ e - (1 + e • X) := by
    refine X_pow_dvd_iff.2 fun m hm ↦ ?_
    rcases m with _ | _ | m
    · simp
    · simp [coeff_one]
    · lia
  have h' := map_dvd (substAlgHom hs (R := ℤ)) h
  rwa [map_pow, map_sub, map_add, map_one, map_zsmul, coe_substAlgHom, subst_X hs,
    ← coe_zpow_eq_subst_binomialSeries u hu] at h'

/-- The power $p_n^e$ is $1+et^n$ modulo $t^{n+1}$, for every integer `e` ([Avr98, Remark 7.1.1]:
"The binomial expansion of $p_n(t)^{e_n}$ shows"): $p_n^e=(1-(-t)^n)^{\pm e}$. -/
theorem X_pow_succ_dvd_productFactor_zpow_sub (h0 : n ≠ 0) (e : ℤ) :
    (X : ℤ⟦X⟧) ^ (n + 1) ∣ ((productFactor n ^ e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) - (1 + e • X ^ n) := by
  have hu : IsUnit (1 - (-X : ℤ⟦X⟧) ^ n) := by
    rw [isUnit_iff_constantCoeff]
    simp [h0]
  have h (e : ℤ) {y : ℤ⟦X⟧} (hy : (-X : ℤ⟦X⟧) ^ n = y) : (X : ℤ⟦X⟧) ^ (n + 1) ∣
      ((hu.unit ^ e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) - (1 + e • -y) := by
    have h1 := sq_dvd_coe_zpow_sub hu.unit (by simp [h0]) e
    rw [IsUnit.unit_spec, sub_sub_cancel_left] at h1
    subst hy
    refine dvd_trans ?_ h1
    rw [neg_sq, ← pow_mul, neg_pow]
    exact (pow_dvd_pow X (by lia)).mul_left _
  rcases Nat.even_or_odd n with hn | hn
  · have hp : productFactor n = hu.unit⁻¹ := by
      simp only [productFactor, h0, Nat.not_odd_iff_even.2 hn, dite_false, ite_false]
    have h' := h (-e) (hn.neg_pow X)
    rwa [neg_smul_neg, zpow_neg, ← inv_zpow, ← hp] at h'
  · have hp : productFactor n = hu.unit := by
      simp only [productFactor, h0, hn, dite_false, ite_true]
    have h' := h e (hn.neg_pow X)
    rwa [neg_neg, ← hp] at h'

/-- The partial product $\prod_{h=1}^np_h(t)^{e_h}$. -/
noncomputable def partialProduct (e : ℕ → ℤ) (n : ℕ) : ℤ⟦X⟧ˣ :=
  ∏ h ∈ Icc 1 n, productFactor h ^ e h

/-- The empty partial product $\prod_{h=1}^{0} p_h(t)^{e_h}$ is $1$. -/
@[simp]
theorem partialProduct_zero (e : ℕ → ℤ) : partialProduct e 0 = 1 := by simp [partialProduct]

/-- The partial product $\prod_{h=1}^{n+1} p_h(t)^{e_h}$ is the one up to $n$ multiplied by
$p_{n+1}(t)^{e_{n+1}}$. -/
theorem partialProduct_succ (e : ℕ → ℤ) (n : ℕ) :
    partialProduct e (n + 1) = partialProduct e n * productFactor (n + 1) ^ e (n + 1) := by
  rw [partialProduct, prod_Icc_succ_top (by lia), partialProduct]

/-- The partial product $\prod_{h=1}^{n} p_h(t)^{e_h}$ depends only on the exponents
$e_1, \dots, e_n$. -/
theorem partialProduct_congr {e e' : ℕ → ℤ} (h : ∀ k, 1 ≤ k → k ≤ n → e k = e' k) :
    partialProduct e n = partialProduct e' n :=
  prod_congr rfl fun k hk ↦ by rw [h k (mem_Icc.1 hk).1 (mem_Icc.1 hk).2]

/-- If the exponent of one factor $p_m$ increases by one, then the partial products from `m` on are
multiplied by $p_m$. -/
theorem partialProduct_add_ite (e : ℕ → ℤ) {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    partialProduct (fun k ↦ e k + if k = m then 1 else 0) n =
      partialProduct e n * if m ≤ n then productFactor m else 1 := by
  simp only [partialProduct, zpow_add, prod_mul_distrib]
  congr 1
  split_ifs with h
  · rw [prod_eq_single_of_mem m (mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hm, h⟩) fun b _ hb ↦ by
      rw [ite_eq_right hb, zpow_zero], ite_eq_left rfl, zpow_one]
  · refine prod_eq_one fun b hb ↦ ?_
    have hbm : b ≠ m := by
      have := mem_Icc.1 hb
      lia
    rw [ite_eq_right hbm, zpow_zero]

/-- The partial product $\prod_{h=1}^{n} p_h(t)^{e_h}$, a power series over $\mathbb Z$, has
constant coefficient $1$. -/
theorem constantCoeff_partialProduct (e : ℕ → ℤ) (n : ℕ) :
    constantCoeff (partialProduct e n : ℤ⟦X⟧) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := X_dvd_iff.1 ((dvd_pow_self (X : ℤ⟦X⟧) (n + 1).succ_ne_zero).trans
      (X_pow_succ_dvd_productFactor_zpow_sub n.succ_ne_zero (e (n + 1))))
    rw [partialProduct_succ, Units.val_mul, map_mul, ih, one_mul]
    simpa [sub_eq_zero] using h

/-- The partial product up to `n + 1` is the one up to `n` plus $e_{n+1}t^{n+1}$, modulo
$t^{n+2}$. -/
theorem X_pow_dvd_partialProduct_succ_sub (e : ℕ → ℤ) (n : ℕ) :
    (X : ℤ⟦X⟧) ^ (n + 2) ∣ (partialProduct e (n + 1) : ℤ⟦X⟧) -
      ((partialProduct e n).val + e (n + 1) • X ^ (n + 1)) := by
  obtain ⟨a, ha⟩ := X_pow_succ_dvd_productFactor_zpow_sub n.succ_ne_zero (e (n + 1))
  obtain ⟨b, hb⟩ : (X : ℤ⟦X⟧) ∣ (partialProduct e n).val - 1 :=
    (X_dvd_iff (R := ℤ)).2 (by simp [constantCoeff_partialProduct])
  refine ⟨(partialProduct e n).val * a + e (n + 1) • b, ?_⟩
  rw [partialProduct_succ, Units.val_mul]
  simp only [zsmul_eq_mul, Nat.succ_eq_add_one] at ha ⊢
  linear_combination (partialProduct e n : ℤ⟦X⟧) * ha + (e (n + 1) : ℤ⟦X⟧) * X ^ (n + 1) * hb

/-- The exponent $e_n$ in the product decomposition of a power series `P`: the coefficient of
$t^n$ in the difference of `P` and of the product $\prod_{h<n}p_h(t)^{e_h}$.  It is meaningful for
`P` with constant coefficient `1` and $n\ge1$; $e_0=0$. -/
noncomputable def productExponent (P : ℤ⟦X⟧) : ℕ → ℤ
  | 0 => 0
  | n + 1 => coeff (R := ℤ) (n + 1) P - coeff (R := ℤ) (n + 1)
      ((∏ h : Fin n, productFactor (h + 1) ^ productExponent P (h + 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)

/-- The exponent $e_0$ in the product decomposition of a power series is $0$ by convention. -/
@[simp]
theorem productExponent_zero (P : ℤ⟦X⟧) : productExponent P 0 = 0 := by rw [productExponent]

/-- The recursion for the exponents. -/
theorem productExponent_succ (P : ℤ⟦X⟧) (n : ℕ) : productExponent P (n + 1) =
    coeff (n + 1) P - coeff (n + 1) (partialProduct (productExponent P) n : ℤ⟦X⟧) := by
  rw [productExponent, partialProduct, Fin.prod_univ_eq_prod_range
    (fun h ↦ productFactor (h + 1) ^ productExponent P (h + 1)) n, range_eq_Ico,
    prod_Ico_add' (fun h ↦ productFactor h ^ productExponent P h), zero_add,
    Ico_add_one_right_eq_Icc]

/-- The coefficient of $t^{n+1}$ in the partial product up to `n + 1`. -/
theorem coeff_partialProduct_succ (e : ℕ → ℤ) (n : ℕ) :
    coeff (n + 1) (partialProduct e (n + 1) : ℤ⟦X⟧) =
      coeff (n + 1) (partialProduct e n : ℤ⟦X⟧) + e (n + 1) := by
  have h := X_pow_dvd_iff.1 (X_pow_dvd_partialProduct_succ_sub e n) (n + 1) (Nat.lt_succ_self _)
  simpa [sub_eq_zero, coeff_X_pow] using h

/-- The coefficients of degree at most `n` of the partial products from `n` on agree. -/
theorem coeff_partialProduct_succ_of_le (e : ℕ → ℤ) {m n : ℕ} (h : m ≤ n) :
    coeff m (partialProduct e (n + 1) : ℤ⟦X⟧) = coeff m (partialProduct e n : ℤ⟦X⟧) := by
  have h' := X_pow_dvd_iff.1 (X_pow_dvd_partialProduct_succ_sub e n) m (by lia)
  have : m ≠ n + 1 := by lia
  simpa [sub_eq_zero, coeff_X_pow, this] using h'

/-- A power series with constant coefficient `1` is congruent modulo $t^{n+1}$ to the product of
the $p_h(t)^{e_h}$, $h\le n$, for its exponents $e_h$. -/
theorem X_pow_dvd_sub_partialProduct_productExponent {P : ℤ⟦X⟧} (hP : constantCoeff P = 1)
    (n : ℕ) : (X : ℤ⟦X⟧) ^ (n + 1) ∣ P - partialProduct (productExponent P) n := by
  refine X_pow_dvd_iff.2 fun m hm ↦ ?_
  rw [map_sub, sub_eq_zero]
  induction n with
  | zero =>
    obtain rfl : m = 0 := by lia
    simp [hP]
  | succ n ih =>
    rcases (Nat.le_of_lt_succ hm).lt_or_eq with h | rfl
    · rw [coeff_partialProduct_succ_of_le _ (Nat.le_of_lt_succ h), ih h]
    · rw [coeff_partialProduct_succ, productExponent_succ]
      ring

/-- The partial products up to `N` and up to $n\le N$ are congruent modulo $t^{n+1}$. -/
theorem X_pow_dvd_partialProduct_sub_partialProduct (e : ℕ → ℤ) {N : ℕ} (h : n ≤ N) :
    (X : ℤ⟦X⟧) ^ (n + 1) ∣ (partialProduct e N).val - (partialProduct e n).val := by
  refine X_pow_dvd_iff.2 fun m hm ↦ ?_
  rw [map_sub, sub_eq_zero]
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih => rw [coeff_partialProduct_succ_of_le _ (by lia), ih]

/-- The exponents of `P` up to `N` are determined by the congruence of `P` with the partial product
up to `N` modulo $t^{N+1}$. -/
theorem productExponent_eq_of_X_pow_dvd {P : ℤ⟦X⟧} {e : ℕ → ℤ} {N : ℕ}
    (h : (X : ℤ⟦X⟧) ^ (N + 1) ∣ P - partialProduct e N) (hn : n ≠ 0) (hnN : n ≤ N) :
    productExponent P n = e n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h := dvd_add ((pow_dvd_pow (X : ℤ⟦X⟧) (Nat.succ_le_succ hnN)).trans h)
      (X_pow_dvd_partialProduct_sub_partialProduct e hnN)
    rw [sub_add_sub_cancel] at h
    have hc := X_pow_dvd_iff.1 h (n + 1) (Nat.lt_succ_self _)
    rw [map_sub, sub_eq_zero, coeff_partialProduct_succ] at hc
    rw [Nat.succ_eq_add_one, productExponent_succ, hc, partialProduct_congr fun k h1 hk ↦
      ih k (Nat.lt_succ_of_le hk) (Nat.ne_of_gt h1) ((Nat.le_succ_of_le hk).trans hnN)]
    ring

/-- The exponents are determined by the congruences of `P` with the partial products. -/
theorem eq_productExponent_of_forall_X_pow_dvd {P : ℤ⟦X⟧} {e : ℕ → ℤ}
    (h : ∀ n, (X : ℤ⟦X⟧) ^ (n + 1) ∣ P - partialProduct e n) (hn : n ≠ 0) :
    e n = productExponent P n :=
  (productExponent_eq_of_X_pow_dvd (h n) hn le_rfl).symm

/-- The exponents of a finite product of the factors. -/
theorem productExponent_partialProduct {e : ℕ → ℤ} {N : ℕ} (he : ∀ k > N, e k = 0) (hn : n ≠ 0) :
    productExponent (partialProduct e N).val n = e n := by
  refine (eq_productExponent_of_forall_X_pow_dvd (fun m ↦ ?_) hn).symm
  rcases le_total m N with h | h
  · exact X_pow_dvd_partialProduct_sub_partialProduct e h
  · have : partialProduct e m = partialProduct e N := by
      induction m, h using Nat.le_induction with
      | base => rfl
      | succ m hm ih => rw [partialProduct_succ, ih, he _ (by lia), zpow_zero, mul_one]
    rw [this, sub_self]
    exact dvd_zero _

/-- **[Avr98, Remark 7.1.1].** The product decomposition of a power series with constant
coefficient `1`.

Source statement: "For each formal power series $P(t)=1+\sum_{j=1}^\infty b_jt^j$ with
$b_j\in\mathbb Z$, there exist uniquely defined $e_n\in\mathbb Z$, such that
$P(t)=\prod_{i=1}^\infty(1+t^{2i-1})^{e_{2i-1}}/\prod_{i=1}^\infty(1-t^{2i})^{e_{2i}}$ where the
product converges in the `(t)`-adic topology of the ring $\mathbb Z[[t]]$."

The convergence of the product to `P` is stated as the congruence of `P` and of the product of the
factors with $h\le n$ modulo $t^{n+1}$, for all `n`; the exponents are indexed by the natural
numbers, with $e_0=0$. -/
@[paper Avr98 "7.1.1"]
theorem existsUnique_forall_X_pow_dvd_sub_partialProduct {P : ℤ⟦X⟧} (hP : constantCoeff P = 1) :
    ∃! e : ℕ → ℤ, e 0 = 0 ∧ ∀ n, (X : ℤ⟦X⟧) ^ (n + 1) ∣ P - partialProduct e n := by
  refine ⟨productExponent P, ⟨productExponent_zero P,
    X_pow_dvd_sub_partialProduct_productExponent hP⟩, fun e ⟨h0, he⟩ ↦ funext fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [h0, productExponent_zero]
  · exact eq_productExponent_of_forall_X_pow_dvd he hn

/-- The coefficients of a product of the factors with non-negative exponents are non-negative. -/
theorem coeff_prod_productFactor_zpow_nonneg (s : Finset ℕ) {e : ℕ → ℤ} (he : ∀ h ∈ s, 0 ≤ e h)
    (m : ℕ) : 0 ≤ coeff m ((∏ h ∈ s, productFactor h ^ e h : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  have hmul {P Q : ℤ⟦X⟧} (hP : ∀ m, 0 ≤ coeff m P) (hQ : ∀ m, 0 ≤ coeff m Q) (m : ℕ) :
      0 ≤ coeff m (P * Q) := by
    rw [coeff_mul]
    exact sum_nonneg fun _ _ ↦ mul_nonneg (hP _) (hQ _)
  have hone (m : ℕ) : 0 ≤ coeff m (1 : ℤ⟦X⟧) := by
    rw [coeff_one]
    split_ifs <;> simp
  have hfac (h m : ℕ) : 0 ≤ coeff m (productFactor h).val := by
    rcases eq_or_ne h 0 with rfl | h0
    · simpa [productFactor] using hone m
    · rw [coeff_productFactor h0]
      split_ifs <;> simp
  have hpow (h k m : ℕ) : 0 ≤ coeff m ((productFactor h).val ^ k) := by
    induction k generalizing m with
    | zero => simpa using hone m
    | succ k ih => exact pow_succ (productFactor h).val k ▸ hmul ih (hfac h) m
  induction s using Finset.cons_induction generalizing m with
  | empty => simpa using hone m
  | cons h s hs ih =>
    rw [prod_cons, Units.val_mul]
    refine hmul (fun m ↦ ?_) (ih fun k hk ↦ he k (mem_cons_of_mem hk)) m
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (he h (mem_cons_self h s))
    rw [hk, zpow_natCast, Units.val_pow_eq_pow_val]
    exact hpow h k m

/-- If the exponents are non-negative, $e_1>0$ and $e_2>0$, then the product contains the factor
$(1+t)/(1-t^2)=1/(1-t)$, and the coefficients of its product with $1-t$ are non-negative. -/
theorem coeff_partialProduct_mul_one_sub_X_nonneg {e : ℕ → ℤ} (he : ∀ h, 0 ≤ e h) (h₁ : 0 < e 1)
    (h₂ : 0 < e 2) (hn : 2 ≤ n) (m : ℕ) :
    0 ≤ coeff m ((partialProduct e n : ℤ⟦X⟧) * (1 - X)) := by
  have h12 : ((productFactor 1 * productFactor 2 : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) * (1 - X) = 1 := by
    have h := productFactor_mul_one_sub_of_even even_two two_ne_zero
    rw [Units.val_mul, coe_productFactor_of_odd odd_one]
    linear_combination h
  let e' : ℕ → ℤ := fun h ↦ if h = 1 ∨ h = 2 then e h - 1 else e h
  have hprod : partialProduct e n = productFactor 1 * productFactor 2 * partialProduct e' n := by
    induction n, hn using Nat.le_induction with
    | base =>
      have h (a b : ℤ⟦X⟧ˣ) (k l : ℤ) : a ^ k * b ^ l = a * b * (a ^ (k - 1) * b ^ (l - 1)) := by
        rw [mul_mul_mul_comm, ← zpow_one_add, ← zpow_one_add, add_sub_cancel, add_sub_cancel]
      simpa [partialProduct_succ, e'] using h _ _ _ _
    | succ n hn ih =>
      rw [partialProduct_succ, partialProduct_succ, ih, mul_assoc,
        show e' (n + 1) = e (n + 1) from ite_eq_right (by lia)]
  rw [hprod, Units.val_mul, mul_right_comm, h12, one_mul]
  refine coeff_prod_productFactor_zpow_nonneg _ (fun h _ ↦ ?_) m
  have := he h
  simp only [e']
  split_ifs with hh
  · rcases hh with rfl | rfl <;> lia
  · exact this

end PowerSeries
