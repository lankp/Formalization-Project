/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Polynomial/Numerical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Numerical polynomials

A function on `ℤ ^ r` whose first differences are given by rational polynomials is itself given by
one.

## Main results

* `Polynomial.exists_antidifference`, `MvPolynomial.exists_antidifference_update`: rational
  polynomials are first differences of polynomials of degree one more.
* `MvPolynomial.exists_totalDegree_le_of_forall_fwdDiff`: a function on `ℤ ^ r` whose first
  differences are given by rational polynomials of total degree at most `d` is given by one of total
  degree at most `d + 1`.
* `MvPolynomial.sum_neg_one_pow_mul_eval_indicator_eq_coeff_one`: the coefficient of `n₁ ⋯ n_d` as
  an alternating sum of values.

## References

* [Stacks Project, Tag 027X](https://stacks.math.columbia.edu/tag/027X)
* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
-/

namespace Polynomial

/-- The first difference of the falling factorial of length `n + 1` is `n + 1` times the falling
factorial of length `n`. -/
public theorem eval_descPochhammer_succ_sub (n : ℕ) (x : ℚ) :
    (descPochhammer ℚ (n + 1)).eval (x + 1) - (descPochhammer ℚ (n + 1)).eval x
      = (n + 1) * (descPochhammer ℚ n).eval x := by
  have h1 : (descPochhammer ℚ (n + 1)).eval (x + 1) = (x + 1) * (descPochhammer ℚ n).eval x := by
    rw [descPochhammer_succ_left (R := ℚ) n]
    simp [eval_comp]
  rw [h1, descPochhammer_succ_eval]
  ring

/-- Subtracting a multiple of a falling factorial lowers the degree. -/
private theorem natDegree_sub_C_mul_descPochhammer_le {d : ℕ} {p : ℚ[X]}
    (hp : p.natDegree ≤ d + 1) :
    (p - C (p.coeff (d + 1)) * descPochhammer ℚ (d + 1)).natDegree ≤ d := by
  have hcoeff : (descPochhammer ℚ (d + 1)).coeff (d + 1) = 1 := by
    simpa only [leadingCoeff, descPochhammer_natDegree] using
      (monic_descPochhammer ℚ (d + 1)).leadingCoeff
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | h
  · simp [hcoeff]
  · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hp.trans_lt h),
      coeff_eq_zero_of_natDegree_lt ((descPochhammer_natDegree ℚ (d + 1)).trans_lt h), mul_zero,
      sub_zero]

/-- Every rational polynomial of degree at most `d` is the first difference of one of degree at most
`d + 1` that vanishes at `0`. -/
public theorem exists_antidifference (d : ℕ) : ∀ p : Polynomial ℚ, p.natDegree ≤ d →
    ∃ P : Polynomial ℚ, P.natDegree ≤ d + 1 ∧ P.eval 0 = 0 ∧
      ∀ x : ℚ, P.eval (x + 1) - P.eval x = p.eval x := by
  induction d with
  | zero =>
    intro p hp
    refine ⟨C (p.coeff 0) * X, ?_, by simp, fun x ↦ ?_⟩
    · simpa using (natDegree_C_mul_le _ _).trans (by simp)
    · rw [eq_C_of_natDegree_le_zero hp]; simp; ring
  | succ d ih =>
    intro p hp
    let c := p.coeff (d + 1)
    obtain ⟨P, hPdeg, hP₀, hP⟩ := ih _ (natDegree_sub_C_mul_descPochhammer_le hp)
    refine ⟨C (c / (d + 1 + 1)) * descPochhammer ℚ (d + 1 + 1) + P, ?_, ?_, fun x ↦ ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le ?_ (by lia))
      exact (natDegree_C_mul_le _ _).trans (by simp)
    · simp [hP₀, descPochhammer_ne_zero_eval_zero]
    · have h := eval_descPochhammer_succ_sub (d + 1) x
      have hP := hP x
      have hc : c / (d + 1 + 1) * ((d : ℚ) + 1 + 1) = c := div_mul_cancel₀ _ (by positivity)
      push_cast at h
      simp only [eval_sub, eval_mul, eval_C] at hP
      simp only [eval_add, eval_mul, eval_C]
      linarith [congrArg (c / ((d : ℚ) + 1 + 1) * ·) h,
        congrArg (· * eval x (descPochhammer ℚ (d + 1))) hc]

end Polynomial

namespace MvPolynomial

variable {r : ℕ}

/-- Two functions on `ℤ` with the same first difference and the same value at `0` agree. -/
private theorem int_eq_of_fwdDiff_eq {g h : ℤ → ℚ} (h0 : g 0 = h 0)
    (hd : ∀ t : ℤ, g (t + 1) - g t = h (t + 1) - h t) (t : ℤ) : g t = h t := by
  induction t using Int.induction_on with
  | zero => exact h0
  | succ k ih => linarith [hd (k : ℤ)]
  | pred k ih =>
      have := hd (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) from by lia] at this
      linarith

/-- Casting an updated integer point to `ℚ` is updating the cast point. -/
private theorem intCast_update (n : Fin r → ℤ) (i : Fin r) (t : ℤ) :
    (fun j ↦ ((Function.update n i t j : ℤ) : ℚ))
      = Function.update (fun j ↦ (n j : ℚ)) i (t : ℚ) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- Evaluating a one-variable polynomial substituted into the variable `i`. -/
private theorem eval_aeval_X {i : Fin r} (p : Polynomial ℚ) (v : Fin r → ℚ) :
    eval v (Polynomial.aeval (X i : MvPolynomial (Fin r) ℚ) p) = p.eval (v i) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range]; simp

/-- The value of a polynomial is the sum of the values of its monomials. -/
private theorem eval_eq_sum_support_monomial (q : MvPolynomial (Fin r) ℚ) (v : Fin r → ℚ) :
    eval v q = ∑ a ∈ q.support, eval v (monomial a (q.coeff a)) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]

/-- Substituting a variable into a polynomial `p` in one variable gives a polynomial of total degree
at most that of `p`. -/
private theorem totalDegree_aeval_X_le {i : Fin r} (p : Polynomial ℚ) :
    (Polynomial.aeval (X i : MvPolynomial (Fin r) ℚ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans ?_
  simp only [Finset.sup_le_iff, Finset.mem_range]
  intro j hj
  exact (totalDegree_smul_le _ _).trans (by rw [totalDegree_X_pow]; lia)

/-- Erasing one entry of an exponent lowers its weight by that entry. -/
private theorem sum_erase_add_apply (i : Fin r) (a : Fin r →₀ ℕ) :
    (a.erase i).sum (fun _ e ↦ e) + a i = a.sum (fun _ e ↦ e) := by
  rw [add_comm]; exact Finsupp.add_sum_erase' a i (fun _ e ↦ e) (fun _ ↦ rfl)

/-- Splitting one variable off a monomial. -/
private theorem monomial_eq_X_pow_mul_erase (i : Fin r) (a : Fin r →₀ ℕ) (c : ℚ) :
    (monomial a c : MvPolynomial (Fin r) ℚ) = X i ^ a i * monomial (a.erase i) c := by
  rw [← Finsupp.single_add_erase i a, X_pow_eq_monomial, monomial_mul_monomial]; simp

/-- The value of a monomial without the variable `i` does not depend on the coordinate `i`. -/
private theorem eval_update_monomial (i : Fin r) (b : Fin r →₀ ℕ) (c : ℚ) (hb : b i = 0)
    (v : Fin r → ℚ) (y : ℚ) :
    eval (Function.update v i y) (monomial b c) = eval v (monomial b c) := by
  simp only [eval_monomial]
  congr 1
  refine Finsupp.prod_congr fun j hj ↦ ?_
  have : j ≠ i := by rintro rfl; simp [hb] at hj
  simp [Function.update_of_ne this]

/-- Every rational polynomial of total degree at most `d` is the first difference, in a given
variable, of one of total degree at most `d + 1` that vanishes where this variable does. -/
public theorem exists_antidifference_update (i : Fin r) (d : ℕ) (q : MvPolynomial (Fin r) ℚ)
    (hq : q.totalDegree ≤ d) :
    ∃ G : MvPolynomial (Fin r) ℚ, G.totalDegree ≤ d + 1 ∧
      (∀ v : Fin r → ℚ, v i = 0 → eval v G = 0) ∧
      ∀ v : Fin r → ℚ, eval (Function.update v i (v i + 1)) G - eval v G = eval v q := by
  classical
  choose A hAdeg hAzero hAdiff using
    fun k : ℕ ↦ Polynomial.exists_antidifference k (Polynomial.X ^ k) (by simp)
  refine ⟨∑ a ∈ q.support,
      Polynomial.aeval (X i : MvPolynomial (Fin r) ℚ) (A (a i)) *
        monomial (a.erase i) (q.coeff a), ?_, ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans ?_
    simp only [Finset.sup_le_iff]
    intro a ha
    refine (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_aeval_X_le (i := i) (A (a i))).trans (hAdeg (a i))
    have h2 : (monomial (a.erase i) (q.coeff a) : MvPolynomial (Fin r) ℚ).totalDegree
        ≤ (a.erase i).sum (fun _ e ↦ e) := totalDegree_monomial_le _ _
    have h3 : (a.sum fun _ e ↦ e) ≤ d := (le_totalDegree ha).trans hq
    have h4 := sum_erase_add_apply i a
    lia
  · intro v hv
    rw [map_sum]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [map_mul, eval_aeval_X, hv, hAzero, zero_mul]
  · intro v
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib, eval_eq_sum_support_monomial q v]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [map_mul, map_mul, eval_aeval_X, eval_aeval_X, Function.update_self,
      eval_update_monomial i _ _ (by simp) v _, monomial_eq_X_pow_mul_erase i a (q.coeff a),
      map_mul, map_pow, eval_X, ← sub_mul, hAdiff]
    simp

/-- Substituting `0` for one variable does not raise the total degree. -/
public theorem exists_eval_update_zero (i₀ : Fin r) (p : MvPolynomial (Fin r) ℚ) :
    ∃ p' : MvPolynomial (Fin r) ℚ, p'.totalDegree ≤ p.totalDegree ∧
      ∀ v : Fin r → ℚ, eval v p' = eval (Function.update v i₀ 0) p := by
  classical
  refine ⟨∑ a ∈ p.support.filter (fun a ↦ a i₀ = 0), monomial a (p.coeff a), ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans ?_
    simp only [Finset.sup_le_iff, Finset.mem_filter]
    intro a ha
    exact (totalDegree_monomial_le a (p.coeff a)).trans (le_totalDegree ha.1)
  · intro v
    rw [map_sum, eval_eq_sum_support_monomial p, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with h
    · exact (eval_update_monomial i₀ a _ h v 0).symm
    · rw [eval_monomial, Finsupp.prod,
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 h) (by simp [h]), mul_zero]

/-- Let `f` depend only on the coordinates in `s`. If its first differences in the directions of `s`
are given by polynomials of total degree at most `d`, then `f` is given by one of total degree at
most `d + 1`. -/
private theorem exists_aux (d : ℕ) :
    ∀ (s : Finset (Fin r)) (f : (Fin r → ℤ) → ℚ) (Q : Fin r → MvPolynomial (Fin r) ℚ),
      (∀ i, (Q i).totalDegree ≤ d) →
      (∀ i ∈ s, ∀ n : Fin r → ℤ, eval (fun j ↦ (n j : ℚ)) (Q i)
          = f (Function.update n i (n i + 1)) - f n) →
      (∀ n m : Fin r → ℤ, (∀ i ∈ s, n i = m i) → f n = f m) →
      ∃ P : MvPolynomial (Fin r) ℚ, P.totalDegree ≤ d + 1 ∧
        ∀ n : Fin r → ℤ, eval (fun j ↦ (n j : ℚ)) P = f n := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun f _ _ _ hdep ↦ ⟨C (f 0), by simp, fun n ↦
    (eval_C _).trans (hdep 0 n (by simp))⟩
  | insert i₀ s' hi₀ ih =>
    intro f Q hdeg hQ hdep
    obtain ⟨G, hGdeg, hG₀, hG⟩ := exists_antidifference_update i₀ d (Q i₀) (hdeg i₀)
    choose R hRdeg hR using fun i ↦ exists_eval_update_zero i₀ (Q i)
    have hne {i} (hi : i ∈ s') : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
    obtain ⟨Φ, hΦdeg, hΦ⟩ := ih (fun n ↦ f (Function.update n i₀ 0)) R
      (fun i ↦ (hRdeg i).trans (hdeg i))
      (fun i hi n ↦ by
        have h := hQ i (Finset.mem_insert_of_mem hi) (Function.update n i₀ 0)
        rwa [intCast_update, Int.cast_zero, ← hR, Function.update_of_ne (hne hi),
          Function.update_comm (hne hi).symm] at h)
      (fun n m h ↦ hdep _ _ fun i hi ↦ by
        obtain rfl | hi := Finset.mem_insert.1 hi
        exacts [by simp, by simp only [Function.update_of_ne (hne hi), h i hi]])
    refine ⟨G + Φ, (totalDegree_add _ _).trans (by lia), fun n ↦ ?_⟩
    rw [← Function.update_eq_self i₀ n]
    refine int_eq_of_fwdDiff_eq (g := fun t ↦ eval (fun j ↦ (Function.update n i₀ t j : ℚ)) (G + Φ))
      (h := fun t ↦ f (Function.update n i₀ t)) ?_ (fun t ↦ ?_) (n i₀)
    · simp [hG₀, hΦ]
    · have h := hG fun j ↦ (Function.update n i₀ t j : ℚ)
      rw [hQ i₀ (Finset.mem_insert_self _ _), Function.update_self, Function.update_idem,
        intCast_update n, Function.update_idem, ← Int.cast_one, ← Int.cast_add, ← intCast_update,
        ← intCast_update] at h
      simp only [map_add, hΦ, Function.update_idem]
      exact (add_sub_add_right_eq_sub _ _ _).trans h

/-- If the first differences of a function on `ℤ ^ r` are given by rational polynomials of total
degree at most `d`, then the function is given by one of total degree at most `d + 1`. -/
public theorem exists_totalDegree_le_of_forall_fwdDiff (d : ℕ) (f : (Fin r → ℤ) → ℚ)
    (Q : Fin r → MvPolynomial (Fin r) ℚ) (hdeg : ∀ i, (Q i).totalDegree ≤ d)
    (hQ : ∀ (i : Fin r) (n : Fin r → ℤ), eval (fun j ↦ (n j : ℚ)) (Q i)
      = f (Function.update n i (n i + 1)) - f n) :
    ∃ P : MvPolynomial (Fin r) ℚ, P.totalDegree ≤ d + 1 ∧
      ∀ n : Fin r → ℤ, eval (fun j ↦ (n j : ℚ)) P = f n :=
  exists_aux d Finset.univ f Q hdeg (fun i _ ↦ hQ i)
    fun _ _ h ↦ congrArg f (_root_.funext fun i ↦ h i (Finset.mem_univ i))

/-- The value of the monomial with exponent `a` at the indicator function of `S` is `1` if `S`
contains the support of `a`, and `0` otherwise. -/
private theorem prod_indicator_pow {d : ℕ} (S : Finset (Fin d)) (a : Fin d →₀ ℕ) :
    ∏ j, (if j ∈ S then (1 : ℚ) else 0) ^ a j = if a.support ⊆ S then 1 else 0 := by
  split_ifs with h
  · refine Finset.prod_eq_one fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · simp [hj]
    · simp [Finsupp.notMem_support_iff.mp fun h' ↦ hj (h h')]
  · obtain ⟨j, hj, hjS⟩ := Finset.not_subset.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjS, Finsupp.mem_support_iff.1 hj])

/-- The alternating sum over the subsets of `Fin d` that contain `T` is `0`, unless `T` is all of
`Fin d`. -/
private theorem sum_neg_one_pow_mul_subset {d : ℕ} (T : Finset (Fin d)) :
    ∑ S : Finset (Fin d), (-1 : ℚ) ^ (d - S.card) * (if T ⊆ S then 1 else 0) =
      if T = Finset.univ then 1 else 0 := by
  calc _ = ∑ U : Finset (Fin d), if U ⊆ Tᶜ then (-1 : ℚ) ^ U.card else 0 :=
        Fintype.sum_equiv compl_involutive.toPerm _ _ fun S ↦ by
          simp [Finset.card_compl]
    _ = ∑ U ∈ Tᶜ.powerset, (-1 : ℚ) ^ U.card := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
    _ = _ := by
        simpa [Finset.compl_eq_empty_iff] using
          congrArg (Int.cast : ℤ → ℚ) (Finset.sum_powerset_neg_one_pow_card (x := Tᶜ))

/-- Among the exponents of total degree at most `d` in `d` variables, only that of `n₁ ⋯ n_d`
contains every variable. -/
private theorem support_eq_univ_iff {d : ℕ} {a : Fin d →₀ ℕ} (ha : (a.sum fun _ e ↦ e) ≤ d) :
    a.support = Finset.univ ↔ a = Finsupp.equivFunOnFinite.symm fun _ ↦ 1 := by
  refine ⟨fun h ↦ Finsupp.ext fun j ↦ ?_, by rintro rfl; ext; simp⟩
  have hle (j) (_ : j ∈ Finset.univ) : 1 ≤ a j :=
    Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 (h ▸ Finset.mem_univ j))
  rw [Finsupp.sum, h] at ha
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp ((Finset.sum_le_sum hle).antisymm (by simpa using ha))
    j (Finset.mem_univ j)).symm

/-- For a polynomial `P` in `d` variables of total degree at most `d`, the sum
`∑_{S ⊆ Fin d} (-1)^{d - |S|} P(1_S)` over the indicator functions of the subsets is the coefficient
of `n₁ ⋯ n_d`. -/
public theorem sum_neg_one_pow_mul_eval_indicator_eq_coeff_one {d : ℕ}
    (P : MvPolynomial (Fin d) ℚ) (hP : P.totalDegree ≤ d) :
    ∑ S : Finset (Fin d), (-1 : ℚ) ^ (d - S.card) *
        eval (fun j ↦ if j ∈ S then (1 : ℚ) else 0) P =
      P.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) := by
  calc _ = ∑ S : Finset (Fin d), ∑ a ∈ P.support,
          P.coeff a * ((-1 : ℚ) ^ (d - S.card) * (if a.support ⊆ S then 1 else 0)) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [eval_eq', Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [prod_indicator_pow, mul_left_comm]
    _ = ∑ a ∈ P.support,
          if a = Finsupp.equivFunOnFinite.symm fun _ ↦ 1 then P.coeff a else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [← Finset.mul_sum, sum_neg_one_pow_mul_subset, mul_ite, mul_one, mul_zero]
        simp only [support_eq_univ_iff ((le_totalDegree ha).trans hP)]
    _ = _ := by
        rw [Finset.sum_ite_eq']
        split_ifs with h
        · rfl
        · exact (notMem_support_iff.mp h).symm

end MvPolynomial
