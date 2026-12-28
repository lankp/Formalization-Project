/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Data.Nat.Choose.AddChoose
public import FourierMukai.ForMathlib.Order.PolynomialGrowth
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial growth bounds the number of weighted variables

If the numbers of monomials of each weight in every finite set of variables with positive
weights are bounded by a sequence of polynomial growth, there are finitely many variables.

## Main results

* `Finset.choose_le_ncard_weight_eq`: for positive weights with least common multiple `N` on a
  finite set `s`, there are at least $\binom{q+|s|-1}{q}$ monomials of weight `q * N`.
* `Finset.card_le_of_forall_ncard_weight_le`: a bound $c(n+1)^{d-1}$ for the numbers of monomials of
  weight `n` allows at most `d` variables.

## References

* [Gul80] T. H. Gulliksen, *On the deviations of a local ring*, Theorem 2.3.

## Tags

polynomial growth, monomial, weight
-/

public section

open Finset

/-- The least common multiple of positive natural numbers is positive. -/
theorem Finset.lcm_pos_of_forall_pos {ι : Type*} (s : Finset ι) {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) : 0 < s.lcm w :=
  Nat.pos_of_ne_zero fun h0 ↦ by
    obtain ⟨i, -, hi⟩ := Finset.lcm_eq_zero_iff.mp h0
    exact (hw i).ne' hi

/-- For positive weights `w` on a finite set `s`, there are finitely many families `ν : s → ℕ`
of a given weight `∑ ν i * w i`. -/
theorem Finset.finite_setOf_sum_mul_eq {ι : Type*} (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (s : Finset ι) (n : ℕ) : {ν : s → ℕ | ∑ i, ν i * w i = n}.Finite := by
  classical
  refine (Set.finite_Iic (fun _ : s ↦ n)).subset fun ν hν i ↦ ?_
  calc ν i ≤ ν i * w i := Nat.le_mul_of_pos_right _ (hw i)
    _ ≤ ∑ j, ν j * w j := Finset.single_le_sum (f := fun j ↦ ν j * w j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = n := hν

/-- For positive weights `w` on a finite set `s`, with least common multiple `N`, the families
of exponents `f` on `s` of sum `q` are determined by the families `i ↦ f i * (N / w i)`. -/
theorem Finset.injOn_mul_lcm_div {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (s : Finset ι) (q : ℕ) :
    Set.InjOn (fun (f : ι →₀ ℕ) (i : s) ↦ f i * (s.lcm w / w i))
      (s.finsuppAntidiag q : Set (ι →₀ ℕ)) := by
  intro f hf f' hf' hff'
  rw [Finset.mem_coe, Finset.mem_finsuppAntidiag] at hf hf'
  ext i
  by_cases hi : i ∈ s
  · exact Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd
      (Finset.lcm_pos_of_forall_pos s hw) (Finset.dvd_lcm hi)) (hw i)) (congrFun hff' ⟨i, hi⟩)
  · rw [Finsupp.notMem_support_iff.mp fun h ↦ hi (hf.2 h),
      Finsupp.notMem_support_iff.mp fun h ↦ hi (hf'.2 h)]

/-- For weights `w` on a finite set `s`, with least common multiple `N`, the family
`i ↦ f i * (N / w i)` attached to a family of exponents `f` on `s` of sum `q` has weight
`q * N`. -/
theorem Finset.sum_mul_lcm_div_mul {ι : Type*} [DecidableEq ι] (w : ι → ℕ) {s : Finset ι}
    {q : ℕ} {f : ι →₀ ℕ} (hf : f ∈ s.finsuppAntidiag q) :
    ∑ i : s, f i * (s.lcm w / w i) * w i = q * s.lcm w := by
  rw [← (Finset.mem_finsuppAntidiag.1 hf).1, Finset.sum_mul, ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, Nat.div_mul_cancel (Finset.dvd_lcm i.2)]

/-- For positive weights `w` on a finite set `s`, with least common multiple `N`, there are at
least $\binom{q + |s| - 1}{q}$ families `ν : s → ℕ` of weight `∑ ν i * w i = q * N`. -/
theorem Finset.choose_le_ncard_weight_eq {ι : Type*} (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (s : Finset ι) (q : ℕ) :
    (#s + q - 1).choose q ≤ {ν : s → ℕ | ∑ i, ν i * w i = q * s.lcm w}.ncard := by
  classical
  calc (#s + q - 1).choose q = #(s.finsuppAntidiag q) :=
        (Finset.card_finsuppAntidiag_nat_eq_choose (s := s) q).symm
    _ = ((fun (f : ι →₀ ℕ) (i : s) ↦ f i * (s.lcm w / w i)) ''
          (s.finsuppAntidiag q : Set (ι →₀ ℕ))).ncard := by
        rw [Set.InjOn.ncard_image (Finset.injOn_mul_lcm_div w hw s q), Set.ncard_coe_finset]
    _ ≤ {ν : s → ℕ | ∑ i, ν i * w i = q * s.lcm w}.ncard :=
      Set.ncard_le_ncard (Set.image_subset_iff.2 fun f hf ↦
        Finset.sum_mul_lcm_div_mul w hf) (Finset.finite_setOf_sum_mul_eq w hw s _)

/-- If the number of families of exponents of weight `n` on every finite set of variables with
positive weights is at most $c(n+1)^{d-1}$, for all `n`, then there are at most `d` variables
([Gul80, Theorem 2.3, proof]: "Let $f$ be a polynomial of degree $d-1$ such that $b_p(k)\le f(p)$
for all $p$.  We shall first show that in the product formula […] there are at most $d$ factors in
the denominator.  Assume to the contrary that there are at least $d+1$ factors.  Then pick $d+1$
such factors […].  Let $N$ be the least common multiple of $2q_1,\ldots,2q_{d+1}$."). Here `d = D +
1`. -/
theorem Finset.card_le_of_forall_ncard_weight_le {ι : Type*} {w : ι → ℕ} (hw : ∀ i, 0 < w i)
    {c D : ℕ} (h : ∀ (s : Finset ι) (n : ℕ),
      {ν : s → ℕ | ∑ i, ν i * w i = n}.ncard ≤ c * (n + 1) ^ D) (t : Finset ι) : #t ≤ D + 1 := by
  by_contra hι
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (show D + 2 ≤ #t from not_le.1 hι)
  set N := s.lcm w
  set q := (D + 1).factorial * (c * (2 * N) ^ D) + 1 with hq
  have h1 : (q + (D + 1)).choose (D + 1) ≤ c * (q * N + 1) ^ D := by
    have := (Finset.choose_le_ncard_weight_eq w hw s q).trans (h s (q * N))
    rwa [hs, show D + 2 + q - 1 = q + (D + 1) by lia, Nat.choose_symm_add] at this
  have h2 : q ^ (D + 1) ≤ (D + 1).factorial * (c * (q * N + 1) ^ D) :=
    (Nat.pow_le_factorial_mul_add_choose q (D + 1)).trans (Nat.mul_le_mul_left _ h1)
  have h3 : (q * N + 1) ^ D ≤ (2 * N) ^ D * q ^ D := by
    rw [← mul_pow]
    have hN : 0 < N := Finset.lcm_pos_of_forall_pos s fun i ↦ hw i
    have hq0 : 0 < q := by lia
    exact Nat.pow_le_pow_left (by nlinarith) D
  have h4 : q ^ (D + 1) ≤ (q - 1) * q ^ D := by
    calc q ^ (D + 1) ≤ (D + 1).factorial * (c * ((2 * N) ^ D * q ^ D)) :=
          h2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3))
      _ = (q - 1) * q ^ D := by rw [hq, Nat.add_sub_cancel]; ring
  have hpos : 0 < q ^ D := Nat.pow_pos (by lia)
  rw [pow_succ, mul_comm] at h4
  exact absurd (Nat.le_of_mul_le_mul_right h4 hpos) (by lia)

/-- If the number of families of exponents of weight `n` on every finite set of variables with
positive weights is at most $c(n+1)^{D}$, for all `n`, then there are finitely many variables, at
most `D + 1`. -/
theorem finite_and_card_le_of_forall_ncard_weight_le {ι : Type*} {w : ι → ℕ} (hw : ∀ i, 0 < w i)
    {c D : ℕ} (h : ∀ (s : Finset ι) (n : ℕ),
      {ν : s → ℕ | ∑ i, ν i * w i = n}.ncard ≤ c * (n + 1) ^ D) :
    Finite ι ∧ Nat.card ι ≤ D + 1 := by
  have hle := Finset.card_le_of_forall_ncard_weight_le hw h
  have hfin : Finite ι := by
    by_contra hι
    rw [not_finite_iff_infinite] at hι
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (D + 2)
    exact absurd (hle s) (by lia)
  have := Fintype.ofFinite ι
  exact ⟨hfin, Nat.card_eq_fintype_card.trans_le (hle Finset.univ)⟩
