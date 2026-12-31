/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntersectionNumberDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Basify

/-!
# A coefficient of a polynomial as a sum of finite differences

## Main results

* `MvPolynomial.sum_neg_one_pow_mul_sub_eval_cons_eq_coeff_one`: let `P` be a polynomial in `d + 1`
  variables of degree at most `d + 1`.  The mixed difference in the last `d` variables of
  `P(a, ·) - P(a - 1, ·)` is the coefficient of `n₁ ⋯ n_{d+1}`

## References

* [Stacks Project, Tag 0EDK](https://stacks.math.columbia.edu/tag/0EDK)
* [Stacks Project, Tag 0EDF](https://stacks.math.columbia.edu/tag/0EDF)
-/

@[expose] public noncomputable section

universe u w

/-- The sum of `(-1)^{d - |S|}` over the subsets `S` of a set with `d` elements that contain `T` is
`1` if `T` is the whole set, and `0` otherwise. -/
private theorem sum_neg_one_pow_mul_ite_subset {d : ℕ} (T : Finset (Fin d)) :
    ∑ S : Finset (Fin d), (-1 : ℚ) ^ (d - S.card) * (if T ⊆ S then 1 else 0) =
      if T = Finset.univ then 1 else 0 := by
  classical
  have hpow : ∀ A : Finset (Fin d),
      ∑ U ∈ A.powerset, (-1 : ℚ) ^ U.card = if A = ∅ then 1 else 0 := by
    intro A
    by_cases hA : A = ∅
    · subst hA; simp
    · rw [ite_eq_right hA]
      have h := Finset.sum_powerset_neg_one_pow_card_of_nonempty
        (Finset.nonempty_iff_ne_empty.2 hA)
      have h' := congrArg (fun z : ℤ ↦ (z : ℚ)) h
      push_cast at h'
      exact h'
  have hstep : ∑ S : Finset (Fin d), (-1 : ℚ) ^ (d - S.card) * (if T ⊆ S then 1 else 0) =
      ∑ U : Finset (Fin d), (-1 : ℚ) ^ U.card * (if U ⊆ Tᶜ then 1 else 0) := by
    refine Fintype.sum_bijective (fun S : Finset (Fin d) ↦ Sᶜ)
      (Function.Involutive.bijective fun S ↦ compl_compl S) _ _ fun S ↦ ?_
    have hcard : (Sᶜ).card = d - S.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    simp only [hcard, Finset.compl_subset_compl]
  have hfilter : (Finset.univ.filter fun U : Finset (Fin d) ↦ U ⊆ Tᶜ) = Tᶜ.powerset := by
    ext U; simp
  calc ∑ S : Finset (Fin d), (-1 : ℚ) ^ (d - S.card) * (if T ⊆ S then 1 else 0)
      = ∑ U : Finset (Fin d), (-1 : ℚ) ^ U.card * (if U ⊆ Tᶜ then 1 else 0) := hstep
    _ = ∑ U ∈ Finset.univ.filter fun U : Finset (Fin d) ↦ U ⊆ Tᶜ, (-1 : ℚ) ^ U.card := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun U _ ↦ by split_ifs <;> simp
    _ = ∑ U ∈ Tᶜ.powerset, (-1 : ℚ) ^ U.card := by rw [hfilter]
    _ = if Tᶜ = ∅ then 1 else 0 := hpow _
    _ = if T = Finset.univ then 1 else 0 := by simp [Finset.compl_eq_empty_iff]

namespace MvPolynomial

/-- The set of the variables other than the first whose exponent in `c` is not zero. -/
private def tailSupport {d : ℕ} (c : Fin (d + 1) →₀ ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun j ↦ c j.succ ≠ 0

private theorem mem_tailSupport {d : ℕ} {c : Fin (d + 1) →₀ ℕ} {j : Fin d} :
    j ∈ tailSupport c ↔ c j.succ ≠ 0 := by
  simp [tailSupport]

/-- The value of the monomial `n ^ c` at `(x, 1_S)` is `x ^ c₀` if the support of the rest of `c` is
contained in `S`, and `0` otherwise. -/
private theorem prod_cons_ite_pow {d : ℕ} (x : ℚ) (S : Finset (Fin d)) (c : Fin (d + 1) →₀ ℕ) :
    ∏ j, (Fin.cons x (fun j ↦ if j ∈ S then (1 : ℚ) else 0) : Fin (d + 1) → ℚ) j ^ c j =
      x ^ c 0 * (if tailSupport c ⊆ S then 1 else 0) := by
  rw [Fin.prod_univ_succ, Fin.cons_zero]
  congr 1
  simp only [Fin.cons_succ]
  split_ifs with h
  · refine Finset.prod_eq_one fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj, one_pow]
    · rw [not_not.1 fun hne ↦ hj (h (mem_tailSupport.2 hne)), pow_zero]
  · obtain ⟨j, hj, hjS⟩ := Finset.not_subset.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [ite_eq_right hjS, zero_pow (mem_tailSupport.1 hj)]

/-- An exponent of degree at most `d + 1` in `d + 1` variables, none of them zero, is
`(1, …, 1)`. -/
private theorem eq_one_of_tailSupport_eq_univ {d : ℕ} {c : Fin (d + 1) →₀ ℕ}
    (hdeg : ∑ j, c j ≤ d + 1) (hc : tailSupport c = Finset.univ) (hc₀ : c 0 ≠ 0) :
    c = Finsupp.equivFunOnFinite.symm fun _ ↦ 1 := by
  have hge (j : Fin (d + 1)) : 1 ≤ c j := by
    refine Nat.one_le_iff_ne_zero.2 (Fin.cases hc₀ (fun j ↦ ?_) j)
    exact mem_tailSupport.1 (hc ▸ Finset.mem_univ j)
  refine Finsupp.ext fun j ↦ ?_
  exact ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ hge j).1
    (le_antisymm (Finset.sum_le_sum fun j _ ↦ hge j) (by simpa using hdeg)) j
      (Finset.mem_univ j)).symm

/-- For an exponent `c` of degree at most `d + 1`, the number `a ^ c₀ - (a - 1) ^ c₀` is `1` if `c =
(1, …, 1)`, and otherwise it is `0` or an exponent of a variable other than the first is. -/
private theorem pow_sub_pow_mul_ite_tailSupport {d : ℕ} {c : Fin (d + 1) →₀ ℕ}
    (hdeg : ∑ j, c j ≤ d + 1) (a : ℚ) :
    (a ^ c 0 - (a - 1) ^ c 0) * (if tailSupport c = Finset.univ then 1 else 0) =
      if c = Finsupp.equivFunOnFinite.symm fun _ ↦ 1 then 1 else 0 := by
  split_ifs with hc hone hone
  · simp [hone]
  · have hc₀ : c 0 = 0 := not_not.1 fun hc₀ ↦ hone (eq_one_of_tailSupport_eq_univ hdeg hc hc₀)
    simp [hc₀]
  · refine absurd (Finset.eq_univ_iff_forall.2 fun j ↦ mem_tailSupport.2 ?_) hc
    simp [hone]
  · rw [mul_zero]

/-- Let `P` be a polynomial in `d + 1` variables of total degree at most `d + 1`.  For each `a`, the
sum

`∑_{S ⊆ Fin d} (-1)^{d - |S|} (P(a, 1_S) - P(a - 1, 1_S))`

is the coefficient of `n₁ ⋯ n_{d+1}` in `P`. -/
theorem sum_neg_one_pow_mul_sub_eval_cons_eq_coeff_one {d : ℕ}
    (P : MvPolynomial (Fin (d + 1)) ℚ) (hP : P.totalDegree ≤ d + 1) (a : ℚ) :
    ∑ S : Finset (Fin d), (-1 : ℚ) ^ (d - S.card) *
        (eval (Fin.cons a fun j ↦ if j ∈ S then (1 : ℚ) else 0) P -
          eval (Fin.cons (a - 1) fun j ↦ if j ∈ S then (1 : ℚ) else 0) P) =
      P.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) := by
  classical
  have heval (x : ℚ) (S : Finset (Fin d)) :
      eval (Fin.cons x fun j ↦ if j ∈ S then (1 : ℚ) else 0) P =
        ∑ c ∈ P.support, P.coeff c * (x ^ c 0 * (if tailSupport c ⊆ S then 1 else 0)) := by
    rw [eval_eq']
    exact Finset.sum_congr rfl fun c _ ↦ by rw [prod_cons_ite_pow x S c]
  have hdeg {c : Fin (d + 1) →₀ ℕ} (hc : c ∈ P.support) : ∑ j, c j ≤ d + 1 := by
    rw [← Finsupp.sum_fintype c (fun _ e ↦ e) fun _ ↦ rfl]
    exact (le_totalDegree hc).trans hP
  have hterm (c : Fin (d + 1) →₀ ℕ) (hc : c ∈ P.support) :
      ∑ S : Finset (Fin d), (-1 : ℚ) ^ (d - S.card) *
          (P.coeff c * (a ^ c 0 * (if tailSupport c ⊆ S then 1 else 0)) -
            P.coeff c * ((a - 1) ^ c 0 * (if tailSupport c ⊆ S then 1 else 0))) =
        if c = Finsupp.equivFunOnFinite.symm fun _ ↦ 1 then P.coeff c else 0 := by
    calc _ = P.coeff c * ((a ^ c 0 - (a - 1) ^ c 0) * ∑ S : Finset (Fin d),
            (-1 : ℚ) ^ (d - S.card) * (if tailSupport c ⊆ S then 1 else 0)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ ↦ by ring
      _ = _ := by
          rw [sum_neg_one_pow_mul_ite_subset, pow_sub_pow_mul_ite_tailSupport (hdeg hc), mul_ite,
            mul_one, mul_zero]
  simp only [heval, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff]
  exact fun h ↦ (notMem_support_iff.1 h).symm

end MvPolynomial
