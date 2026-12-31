/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Algebraically independent power series

For every `n` there are `n` power series in one variable without constant term that are
algebraically independent over the ring of coefficients.  With $B_j = 2^{(n + 2)^j}$ they are the
series $f_i = \sum_j t^{B_j^{i + 1}}$ for `i < n`: up to the degree $B_j$ the monomials in the
partial sums have different degrees, by the digits in the base $B_j$.

## Main results

* `PowerSeries.exists_algebraicIndependent`: the algebraically independent power series.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 1, Theorem 2, footnote.

## Tags

power series, algebraic independence
-/

@[expose] public section

open Finset Polynomial

namespace PowerSeries

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A number has at most one expansion in the base `B` with `n` digits. -/
private theorem sum_mul_pow_injOn (B : ℕ) : ∀ {n : ℕ} {a b : Fin n → ℕ}, (∀ i, a i < B) →
    (∀ i, b i < B) → ∑ i, a i * B ^ (i : ℕ) = ∑ i, b i * B ^ (i : ℕ) → a = b
  | 0, _, _, _, _, _ => Subsingleton.elim _ _
  | n + 1, a, b, ha, hb, h => by
    have h1 (a : Fin (n + 1) → ℕ) : ∑ i, a i * B ^ (i : ℕ) =
        a 0 + B * ∑ i : Fin n, a i.succ * B ^ (i : ℕ) := by
      simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, mul_sum,
        pow_succ]
      exact congrArg _ (sum_congr rfl fun i _ ↦ by ring)
    rw [h1, h1] at h
    have h2 : a 0 = b 0 := by
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt, ha 0, hb 0] using congrArg (· % B) h
    have h3 : (fun i : Fin n ↦ a i.succ) = fun i ↦ b i.succ :=
      sum_mul_pow_injOn B (fun i ↦ ha _) (fun i ↦ hb _)
        (Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt (ha 0)) (by lia))
    exact funext (Fin.cases h2 fun i ↦ congrFun h3 i)

/-- The numbers $B_j = 2^{(n + 2)^j}$; they satisfy $B_{j + 1} = B_j^{n + 2}$. -/
private def base (n j : ℕ) : ℕ := 2 ^ (n + 2) ^ j

private theorem base_succ (n j : ℕ) : base n (j + 1) = base n j ^ (n + 2) := by
  rw [base, base, ← pow_mul, pow_succ]

private theorem base_mono (n : ℕ) : Monotone (base n) := fun _ _ h ↦
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by lia) h)

private theorem lt_base (n j : ℕ) : j < base n j :=
  (Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_right two_pos (Nat.lt_pow_self (by lia)).le)

open Classical in
variable (R) in
/-- The power series $\sum_j t^{B_j^{i + 1}}$. -/
private noncomputable def lacunary (n i : ℕ) : PowerSeries R :=
  mk fun m ↦ if ∃ j, m = base n j ^ (i + 1) then 1 else 0

private theorem coeff_lacunary_pow (n i j : ℕ) :
    coeff (base n j ^ (i + 1)) (lacunary R n i) = 1 := by
  rw [lacunary, coeff_mk, ite_eq_left ⟨j, rfl⟩]

private theorem coeff_lacunary_eq_zero {n i m : ℕ} (h : ∀ j, m ≠ base n j ^ (i + 1)) :
    coeff m (lacunary R n i) = 0 := by
  rw [lacunary, coeff_mk, ite_eq_right (not_exists.2 h)]

/-- The sum of the terms of degree less than $B_{j + 1}$ is monic of degree $B_j^{i + 1}$. -/
private theorem monic_trunc_lacunary [Nontrivial R] {i : ℕ} (hi : i < n) (j : ℕ) :
    (trunc (base n (j + 1)) (lacunary R n i)).Monic ∧
      (trunc (base n (j + 1)) (lacunary R n i)).natDegree = base n j ^ (i + 1) := by
  have h1 : 1 < base n j := (Nat.one_lt_two_pow (pow_ne_zero _ (by lia)))
  have hlt : base n j ^ (i + 1) < base n (j + 1) :=
    base_succ n j ▸ Nat.pow_lt_pow_right h1 (by lia)
  have hc : (trunc (base n (j + 1)) (lacunary R n i)).coeff (base n j ^ (i + 1)) = 1 := by
    rw [coeff_trunc, ite_eq_left hlt, coeff_lacunary_pow]
  have hd : (trunc (base n (j + 1)) (lacunary R n i)).natDegree ≤ base n j ^ (i + 1) := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun m hm ↦ ?_
    rw [coeff_trunc]
    refine ite_eq_right_iff.2 fun hm' ↦ ?_
    refine coeff_lacunary_eq_zero ?_
    rintro l rfl
    have h2 : j < l := lt_of_not_ge fun h ↦ hm.not_ge (Nat.pow_le_pow_left (base_mono n h) _)
    exact absurd (hm'.trans_le ((base_mono n h2).trans (Nat.le_self_pow (by lia) _))) (lt_irrefl _)
  have hd' := le_antisymm hd (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, hd', hc], hd'⟩

/-- Let `u i` be monic polynomials of degree $B^{i + 1}$.  A polynomial in `n` variables of total
degree less than `B` is zero if the coefficients of its value at `u` vanish up to degree
$B^{n + 1}$. -/
private theorem exists_coeff_aeval_ne_zero {B : ℕ} {u : Fin n → R[X]}
    (hu : ∀ i, (u i).Monic ∧ (u i).natDegree = B ^ ((i : ℕ) + 1)) {P : MvPolynomial (Fin n) R}
    (hP : P ≠ 0) (hB : P.totalDegree < B) :
    ∃ e < B ^ (n + 1), (MvPolynomial.aeval u P).coeff e ≠ 0 := by
  let w (a : Fin n →₀ ℕ) : ℕ := ∑ i, a i * B ^ ((i : ℕ) + 1)
  have hle (a) (ha : a ∈ P.support) (i) : a i < B :=
    ((a.le_degree i).trans (MvPolynomial.le_totalDegree ha)).trans_lt hB
  have hm (a : Fin n →₀ ℕ) : (∏ i, u i ^ a i).Monic :=
    monic_prod_of_monic _ _ fun i _ ↦ (hu i).1.pow _
  have hw (a : Fin n →₀ ℕ) : (∏ i, u i ^ a i).natDegree = w a := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ (hu i).1.pow _]
    exact sum_congr rfl fun i _ ↦ by rw [(hu i).1.natDegree_pow, (hu i).2]
  obtain ⟨a, ha, hmax⟩ := exists_max_image P.support w (MvPolynomial.support_nonempty.2 hP)
  refine ⟨w a, ?_, ?_⟩
  · have hB0 : 0 < B := (Nat.zero_le _).trans_lt hB
    calc w a ≤ ∑ i, a i * B ^ n := sum_le_sum fun i _ ↦
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB0 i.2)
      _ = a.degree * B ^ n := by rw [← sum_mul, Finsupp.degree_eq_sum]
      _ < B * B ^ n := Nat.mul_lt_mul_of_pos_right
          ((MvPolynomial.le_totalDegree ha).trans_lt hB) (pow_pos hB0 n)
      _ = B ^ (n + 1) := (pow_succ' B n).symm
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finsetSum_coeff, sum_eq_single_of_mem a ha]
    · rw [Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, ← hw, (hm a).coeff_natDegree, mul_one]
      exact MvPolynomial.mem_support_iff.1 ha
    · intro b hb hba
      rw [Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
      rw [hw]
      refine (hmax b hb).lt_of_ne fun h ↦ hba (DFunLike.coe_injective
        (sum_mul_pow_injOn B (hle b hb) (hle a ha) ?_))
      have hB0 : 0 < B := (Nat.zero_le _).trans_lt hB
      refine Nat.eq_of_mul_eq_mul_right hB0 ?_
      simpa only [w, pow_succ, ← mul_assoc, ← sum_mul] using h

variable (R n) in
/-- There are `n` algebraically independent power series in one variable without constant term. -/
theorem exists_algebraicIndependent [Nontrivial R] :
    ∃ f : Fin n → PowerSeries R, AlgebraicIndependent R f ∧ ∀ i, constantCoeff (f i) = 0 := by
  refine ⟨fun i ↦ lacunary R n i, ?_, fun i ↦ ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun P h ↦ ?_
    by_contra hP
    let j := P.totalDegree
    obtain ⟨e, he, h1⟩ := exists_coeff_aeval_ne_zero (B := base n j)
      (fun i ↦ monic_trunc_lacunary (R := R) i.2 j) hP (lt_base n j)
    have he' : e < base n (j + 1) := he.trans (base_succ n j ▸
      Nat.pow_lt_pow_right (Nat.one_lt_two_pow (pow_ne_zero _ (by lia))) (by lia))
    have h2 : MvPolynomial.aeval (fun i : Fin n ↦ lacunary R n i) P -
        ((MvPolynomial.aeval (fun i : Fin n ↦ trunc (base n (j + 1)) (lacunary R n i)) P : R[X]) :
          PowerSeries R) ∈ Ideal.span {X ^ base n (j + 1)} := by
      rw [← Ideal.Quotient.eq]
      let q := Ideal.Quotient.mkₐ R (Ideal.span {(X : PowerSeries R) ^ base n (j + 1)})
      refine congr($(show q.comp (MvPolynomial.aeval _) = (q.comp (coeToPowerSeries.algHom R)).comp
        (MvPolynomial.aeval _) from MvPolynomial.algHom_ext fun i ↦ ?_) P)
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, coeToPowerSeries.algHom_apply]
      refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (X_pow_dvd_iff.2 fun m hm ↦ ?_))
      simp [coeff_trunc, hm]
    have h3 := X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 h2) e he'
    exact h1 (by simpa [h] using h3)
  · rw [← coeff_zero_eq_constantCoeff_apply]
    exact coeff_lacunary_eq_zero fun j ↦ (pow_ne_zero _ (pow_ne_zero _ two_ne_zero)).symm

end PowerSeries
