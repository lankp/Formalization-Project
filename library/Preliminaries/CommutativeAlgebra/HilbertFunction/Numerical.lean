/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HilbertFunction/Numerical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Preliminaries.CommutativeAlgebra.HilbertFunction.DegreeBound
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.Function
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Hilbert functions over a Noetherian local ring

## Main definitions

* `DCAG.HilbertFunction.NumericalPoly.binomPoly`: the polynomial `X choose i` over `ℚ`.
* `DCAG.HilbertFunction.NumericalPoly.binomSum`: the polynomial `∑_{i ≤ r} a i (X choose i)` over
  `ℚ`.

## Main results

* `Ideal.exists_eventually_length_quotient_smul_pow_eq_sum_choose_mul`: for an ideal of definition
  `I` of a Noetherian local ring and a finite module `M`, the lengths of `IⁿM ⧸ Iⁿ⁺¹M` and of
  `M ⧸ Iⁿ⁺¹M` are integer combinations of binomial polynomials in `n` for large `n`.

## References

* [Stacks Project, Tag 00JX](https://stacks.math.columbia.edu/tag/00JX)
* [Stacks Project, Tag 00JZ](https://stacks.math.columbia.edu/tag/00JZ)
* [Stacks Project, Tag 00K3](https://stacks.math.columbia.edu/tag/00K3)
* [Stacks Project, Tag 00K8](https://stacks.math.columbia.edu/tag/00K8)
-/

@[expose] public section

namespace Polynomial

open Filter

/-- Two rational polynomials agreeing at all large natural numbers are equal: their difference
has infinitely many roots. -/
theorem eq_of_eventually_eval_natCast_eq {p q : ℚ[X]}
    (h : ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) = q.eval (n : ℚ)) : p = q := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact eq_of_infinite_eval_eq p q (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ((n + N : ℕ) : ℚ)) (fun a b hab ↦ by simpa using hab)
    (fun n ↦ hN _ (Nat.le_add_left N n)))

end Polynomial

namespace DCAG.HilbertFunction.NumericalPoly

open Filter Finset PolynomialQuotient HilbertSamuel

/-! ### The binomial polynomials -/

section BinomialPoly

open Polynomial

/-- The rational polynomial `X choose i`, of degree `i`, whose value at a natural number `n` is
the binomial coefficient `n.choose i`. -/
@[sga "6 V 2.5"]
noncomputable def binomPoly (i : ℕ) : ℚ[X] :=
  C ((i.factorial : ℚ)⁻¹) * descPochhammer ℚ i

/-- The polynomial `binomPoly i` has degree `i`. -/
theorem binomPoly_degree (i : ℕ) : (binomPoly i).degree = i := by
  rw [binomPoly, degree_C_mul (by positivity),
    degree_eq_natDegree (monic_descPochhammer ℚ i).ne_zero, descPochhammer_natDegree]

/-- The value of `binomPoly i` at a natural number `n` is the binomial coefficient
`n.choose i`. -/
theorem binomPoly_eval (i n : ℕ) : (binomPoly i).eval (n : ℚ) = (n.choose i : ℚ) := by
  rw [binomPoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- A `ℤ`-combination of `binomPoly i` for `i < k` has degree `< k`. -/
theorem degree_sum_binomPoly_lt (k : ℕ) (a : ℕ → ℤ) :
    (∑ i ∈ range k, C (a i : ℚ) * binomPoly i).degree < (k : WithBot ℕ) := by
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  refine Finset.sup_lt_iff (WithBot.bot_lt_coe k) |>.mpr fun i hi ↦ ?_
  rcases eq_or_ne (a i) 0 with h | h
  · simp [h]
  · rw [degree_C_mul (Int.cast_ne_zero.mpr h), binomPoly_degree]
    exact Nat.cast_lt.mpr (mem_range.mp hi)

/-- The rational polynomial `∑_{i ≤ r} a i (X choose i)`. -/
noncomputable def binomSum (r : ℕ) (a : ℕ → ℤ) : ℚ[X] :=
  ∑ i ∈ range (r + 1), C (a i : ℚ) * binomPoly i

/-- The value of `binomSum r a` at a natural number `n` is the integer
`∑_{i ≤ r} (n choose i) * a i`. -/
theorem binomSum_eval (r : ℕ) (a : ℕ → ℤ) (n : ℕ) :
    (binomSum r a).eval (n : ℚ) = ((∑ i ∈ range (r + 1), (n.choose i : ℤ) * a i : ℤ) : ℚ) := by
  simp only [binomSum, eval_finsetSum, eval_mul, eval_C, binomPoly_eval, Int.cast_sum,
    Int.cast_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring

/-- If the top coefficient `a r` is nonzero, then `binomSum r a` has degree exactly `r`. -/
theorem binomSum_degree (r : ℕ) (a : ℕ → ℤ) (h : a r ≠ 0) : (binomSum r a).degree = r := by
  rw [binomSum, Finset.sum_range_succ, degree_add_eq_right_of_degree_lt,
    degree_C_mul (Int.cast_ne_zero.mpr h), binomPoly_degree]
  rw [degree_C_mul (Int.cast_ne_zero.mpr h), binomPoly_degree]
  exact degree_sum_binomPoly_lt r a

end BinomialPoly

/-! ### The filtration attached to a submodule, and its length increments -/

/-- The subquotient `↥P ⧸ Q.submoduleOf P` has the length of the image of `P` in `M ⧸ Q`. -/
private lemma length_subquotient_eq_length_map_mkQ {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] (P Q : Submodule R M) :
    Module.length R (↥P ⧸ Q.submoduleOf P) = Module.length R ↥(P.map Q.mkQ) := by
  have e := (LinearMap.quotKerEquivRange (Q.mkQ.domRestrict P)).length_eq
  rwa [LinearMap.ker_domRestrict, Submodule.ker_mkQ, LinearMap.range_domRestrict] at e

section Filtration

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The `d`-th step `I ^ d N + I ^ (d + 1) M` of the `I`-adic filtration of `M` attached to a
submodule `N` of `M`. -/
private def filt (I : Ideal R) (N : Submodule R M) (d : ℕ) : Submodule R M :=
  I ^ d • N ⊔ I ^ (d + 1) • (⊤ : Submodule R M)

private lemma filt_mono (I : Ideal R) {N N' : Submodule R M} (h : N' ≤ N) (d : ℕ) :
    filt I N' d ≤ filt I N d :=
  sup_le_sup_right (Submodule.smul_mono le_rfl h) _

private lemma le_filt (I : Ideal R) (N : Submodule R M) (d : ℕ) :
    I ^ (d + 1) • (⊤ : Submodule R M) ≤ filt I N d := le_sup_right

/-- `I ^ (d + 1) M ⊆ I ^ d M`. -/
private lemma pow_succ_smul_top_le (I : Ideal R) (d : ℕ) :
    I ^ (d + 1) • (⊤ : Submodule R M) ≤ I ^ d • (⊤ : Submodule R M) :=
  Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_succ d)) le_rfl

private lemma filt_top (I : Ideal R) (d : ℕ) :
    filt I (⊤ : Submodule R M) d = I ^ d • (⊤ : Submodule R M) :=
  sup_eq_left.mpr (pow_succ_smul_top_le I d)

private lemma filt_smul_top (I : Ideal R) {J : Ideal R} (hJ : J ≤ I) (d : ℕ) :
    filt I (J • (⊤ : Submodule R M)) d = I ^ (d + 1) • (⊤ : Submodule R M) := by
  refine sup_eq_right.mpr ?_
  rw [← Submodule.mul_smul, pow_succ]
  exact Submodule.smul_mono (Ideal.mul_mono le_rfl hJ) le_rfl

/-- `I ^ j` carries the `d`-th step of the filtration onto the `(d + j)`-th: the associated graded
module is generated in degree zero. -/
private lemma smul_filt (I : Ideal R) (N : Submodule R M) (d j : ℕ) :
    I ^ j • filt I N d = filt I N (d + j) := by
  have h1 : I ^ j • (I ^ d • N) = I ^ (d + j) • N := by
    rw [← Submodule.mul_smul, ← pow_add, add_comm]
  have h2 : I ^ j • (I ^ (d + 1) • (⊤ : Submodule R M))
      = I ^ (d + j + 1) • (⊤ : Submodule R M) := by
    rw [← Submodule.mul_smul, ← pow_add, show j + (d + 1) = d + j + 1 from by lia]
  rw [filt, filt, Submodule.smul_sup, h1, h2]

private lemma filt_sup_span_singleton (I : Ideal R) (ν : M) (N' : Submodule R M) (d : ℕ) :
    filt I (Submodule.span R {ν} ⊔ N') d
      = I ^ d • Submodule.span R {ν} ⊔ filt I N' d := by
  rw [filt, filt, Submodule.smul_sup, sup_assoc]

/-- The length of `M ⧸ A`, as a natural number. It is `0` if the length is
infinite. -/
private noncomputable def len (A : Submodule R M) : ℕ := (Module.length R (M ⧸ A)).toNat

/-- The length increment of a pair `N' ≤ N` of submodules at level `d`: the length of
`P N d / P N' d`. -/
private noncomputable def lenIncr (I : Ideal R) (N N' : Submodule R M) (d : ℕ) : ℤ :=
  (len (filt I N' d) : ℤ) - (len (filt I N d) : ℤ)

private lemma lenIncr_self (I : Ideal R) (N : Submodule R M) (d : ℕ) : lenIncr I N N d = 0 := by
  simp [lenIncr]

private lemma lenIncr_add (I : Ideal R) (N N' N'' : Submodule R M) (d : ℕ) :
    lenIncr I N N'' d = lenIncr I N N' d + lenIncr I N' N'' d := by
  simp only [lenIncr]; ring

/-- The length increment of a pair `N ≤ N` is a numerical polynomial. -/
private lemma isNumericalPoly_lenIncr_self (I : Ideal R) (N : Submodule R M) :
    IsNumericalPolynomial (lenIncr I N N) :=
  (IsNumericalPolynomial.const 0).congr
    (.of_forall fun d ↦ lenIncr_self I N d)

/-- Length increments of `N ≥ N' ≥ N''` that are numerical polynomials add up to one. -/
private lemma isNumericalPoly_lenIncr_trans (I : Ideal R) {N N' N'' : Submodule R M}
    (h₁ : IsNumericalPolynomial (lenIncr I N N'))
    (h₂ : IsNumericalPolynomial (lenIncr I N' N'')) :
    IsNumericalPolynomial (lenIncr I N N'') :=
  (h₁.add h₂).congr (.of_forall fun d ↦ lenIncr_add I N N' N'' d)

/-! ### Monomials and the `I`-adic filtration -/

/-- A homogeneous polynomial of degree `d` all of whose coefficients lie in an ideal `A`, evaluated
at a generating family of `I`, lands in `A * I ^ d`. -/
private lemma aeval_mem_mul_pow {s : ℕ} (x : Fin s → R) (A : Ideal R) {d : ℕ}
    {f : MvPolynomial (Fin s) R} (hf : f.IsHomogeneous d) (hco : ∀ α, f.coeff α ∈ A) :
    MvPolynomial.aeval x f ∈ A * (Ideal.span (Set.range x)) ^ d := by
  classical
  rw [f.as_sum, map_sum]
  refine Ideal.sum_mem _ fun α hα ↦ ?_
  have hsum : ∑ i ∈ α.support, α i = d := by
    have h := hf (MvPolynomial.mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  rw [MvPolynomial.aeval_monomial]
  refine Ideal.mul_mem_mul (by simpa using hco α) ?_
  have h1 : ∀ i ∈ α.support, x i ^ α i ∈ (Ideal.span (Set.range x)) ^ (α i) := fun i _ ↦
    Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _
  have h2 := Ideal.prod_mem_prod h1
  rw [Finset.prod_pow_eq_pow_sum, hsum] at h2
  simpa [Finsupp.prod] using h2

/-- A homogeneous polynomial of degree `d` evaluated at a generating family of `I` lands in
`I ^ d`. -/
private lemma aeval_mem_pow {s : ℕ} (x : Fin s → R) {d : ℕ}
    {f : MvPolynomial (Fin s) R} (hf : f.IsHomogeneous d) :
    MvPolynomial.aeval x f ∈ (Ideal.span (Set.range x)) ^ d := by
  simpa using aeval_mem_mul_pow x ⊤ hf fun _ ↦ trivial

/-- Evaluation at a generating family of `I`, applied to the homogeneous polynomials of degree
`d` and multiplied into `ν`, covers `I ^ d • Rν`. -/
private lemma smul_span_singleton_le_map {s : ℕ} (x : Fin s → R) (ν : M) (d : ℕ) :
    (Ideal.span (Set.range x)) ^ d • Submodule.span R {ν} ≤
      Submodule.map ((LinearMap.toSpanSingleton R M ν) ∘ₗ (MvPolynomial.aeval x).toLinearMap)
        (MvPolynomial.homogeneousSubmodule (Fin s) R d) := by
  induction d with
  | zero =>
    rw [pow_zero, Submodule.one_smul, Submodule.span_le]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have h1 : (1 : MvPolynomial (Fin s) R) ∈ MvPolynomial.homogeneousSubmodule (Fin s) R 0 :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_one _ _)
    simpa using Submodule.mem_map_of_mem
      (f := (LinearMap.toSpanSingleton R M y) ∘ₗ (MvPolynomial.aeval x).toLinearMap) h1
  | succ d ih =>
    rw [pow_succ', Submodule.mul_smul, Submodule.smul_le]
    intro a ha y hy
    obtain ⟨f, hf, hfy⟩ := ih hy
    have hf' : f.IsHomogeneous d := by simpa using hf
    refine Submodule.span_induction (p := fun b _ ↦ b • y ∈ _) ?_ ?_ ?_ ?_ ha
    · rintro b ⟨i, rfl⟩
      refine ⟨MvPolynomial.X i * f, ?_, ?_⟩
      · have hmul := (MvPolynomial.isHomogeneous_X R i).mul hf'
        rw [add_comm] at hmul
        simpa using hmul
      · simp [LinearMap.toSpanSingleton, ← hfy, mul_smul]
    · simp
    · intro u v _ _ hu hv
      rw [add_smul]
      exact Submodule.add_mem _ hu hv
    · intro c u _ hu
      rw [smul_assoc]
      exact Submodule.smul_mem _ _ hu

end Filtration

/-! ### Cyclic modules -/

section GradedPresentation

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {s : ℕ}
  (x : Fin s → R) (ν : M) (N' : Submodule R M)

/-- Evaluation at a generating family of `I`, multiplied into `ν`, carries the homogeneous
polynomials of degree `d` exactly onto `I ^ d • Rν`. -/
private lemma map_toSpanSingleton_homogeneousSubmodule (d : ℕ) :
    Submodule.map ((LinearMap.toSpanSingleton R M ν) ∘ₗ (MvPolynomial.aeval x).toLinearMap)
        (MvPolynomial.homogeneousSubmodule (Fin s) R d)
      = (Ideal.span (Set.range x)) ^ d • Submodule.span R {ν} := by
  refine le_antisymm ?_ (smul_span_singleton_le_map x ν d)
  rintro y ⟨f, hf, rfl⟩
  exact Submodule.smul_mem_smul (aeval_mem_pow x
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hf)) (Submodule.mem_span_singleton_self ν)

/-- `f ↦ f(x) ν` read modulo the `d`-th step of the filtration attached to `N'`. -/
private noncomputable def evalCyc (d : ℕ) :
    MvPolynomial (Fin s) R →ₗ[R] M ⧸ filt (Ideal.span (Set.range x)) N' d :=
  (filt (Ideal.span (Set.range x)) N' d).mkQ ∘ₗ
    LinearMap.toSpanSingleton R M ν ∘ₗ (MvPolynomial.aeval x).toLinearMap

/-- The homogeneous relations of degree `d` between the classes of the `x ^ α ν`, `|α| = d`. -/
private noncomputable def relCyc (d : ℕ) : Submodule R (MvPolynomial (Fin s) R) :=
  LinearMap.ker (evalCyc x ν N' d) ⊓ MvPolynomial.homogeneousSubmodule (Fin s) R d

private lemma mem_relCyc {d : ℕ} {f : MvPolynomial (Fin s) R} :
    f ∈ relCyc x ν N' d ↔
      MvPolynomial.aeval x f • ν ∈ filt (Ideal.span (Set.range x)) N' d ∧ f.IsHomogeneous d := by
  rw [relCyc, Submodule.mem_inf, MvPolynomial.mem_homogeneousSubmodule, LinearMap.mem_ker]
  change (filt (Ideal.span (Set.range x)) N' d).mkQ (MvPolynomial.aeval x f • ν) = 0 ∧ _ ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

private lemma X_mul_mem_relCyc_succ (i : Fin s) {d : ℕ} {f : MvPolynomial (Fin s) R}
    (hf : f ∈ relCyc x ν N' d) : MvPolynomial.X i * f ∈ relCyc x ν N' (d + 1) := by
  rw [mem_relCyc] at hf ⊢
  obtain ⟨hker, hhom⟩ := hf
  refine ⟨?_, ?_⟩
  · have hz : MvPolynomial.aeval x (MvPolynomial.X i * f)
        = x i * MvPolynomial.aeval x f := by simp
    rw [hz, mul_smul]
    have hxi : x i ∈ (Ideal.span (Set.range x)) ^ 1 := by
      rw [pow_one]; exact Ideal.subset_span (Set.mem_range_self i)
    have h2 := Submodule.smul_mem_smul hxi hker
    rwa [smul_filt] at h2
  · have h3 := (MvPolynomial.isHomogeneous_X R i).mul hhom
    rwa [add_comm] at h3

private lemma X_mul_mem_iSup_relCyc (i : Fin s) {f : MvPolynomial (Fin s) R}
    (hf : f ∈ ⨆ d, relCyc x ν N' d) : MvPolynomial.X i * f ∈ ⨆ d, relCyc x ν N' d := by
  have key : (⨆ d, relCyc x ν N' d)
      ≤ Submodule.comap (LinearMap.mulLeft R (MvPolynomial.X i)) (⨆ d, relCyc x ν N' d) :=
    iSup_le fun d _ hg ↦ Submodule.mem_iSup_of_mem (d + 1) (X_mul_mem_relCyc_succ x ν N' i hg)
  exact key hf

private lemma mul_mem_iSup_relCyc (c : MvPolynomial (Fin s) R) :
    ∀ f ∈ (⨆ d, relCyc x ν N' d), c * f ∈ (⨆ d, relCyc x ν N' d) := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    intro f hf
    rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ a hf
  | add p q hp hq =>
    intro f hf
    rw [add_mul]
    exact Submodule.add_mem _ (hp f hf) (hq f hf)
  | mul_X p i hp =>
    intro f hf
    rw [mul_assoc]
    exact hp _ (X_mul_mem_iSup_relCyc x ν N' i hf)

/-- The ideal of all relations: the `R`-span of the homogeneous relations of every degree. It is an
ideal because `I` is generated by the `x i`, so `X i` carries `relCyc x ν N' d` into
`relCyc x ν N' (d + 1)`. -/
private noncomputable def relIdeal : Ideal (MvPolynomial (Fin s) R) where
  carrier := ↑(⨆ d, relCyc x ν N' d)
  add_mem' ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  smul_mem' c _ hf := mul_mem_iSup_relCyc x ν N' c _ hf

private lemma mem_relIdeal {f : MvPolynomial (Fin s) R} :
    f ∈ relIdeal x ν N' ↔ f ∈ ⨆ d, relCyc x ν N' d := Iff.rfl

private lemma homogeneousComponent_mem_relCyc (d : ℕ) {f : MvPolynomial (Fin s) R}
    (hf : f ∈ relIdeal x ν N') : MvPolynomial.homogeneousComponent d f ∈ relCyc x ν N' d := by
  rw [mem_relIdeal] at hf
  have key : (⨆ e, relCyc x ν N' e)
      ≤ Submodule.comap (MvPolynomial.homogeneousComponent d) (relCyc x ν N' d) := by
    refine iSup_le fun e g hg ↦ ?_
    rw [Submodule.mem_comap, MvPolynomial.homogeneousComponent_of_mem hg.2]
    split
    · next h => subst h; exact hg
    · exact Submodule.zero_mem _
  exact key hf

private lemma mem_relCyc_of_mem_relIdeal {d : ℕ} {f : MvPolynomial (Fin s) R}
    (hf : f ∈ relIdeal x ν N') (hhom : f.IsHomogeneous d) : f ∈ relCyc x ν N' d := by
  have h := homogeneousComponent_mem_relCyc x ν N' d hf
  rwa [MvPolynomial.homogeneousComponent_eq_self hhom] at h

private lemma relIdeal_eq_span :
    relIdeal x ν N' = Ideal.span (⋃ d, (relCyc x ν N' d : Set (MvPolynomial (Fin s) R))) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro f hf
    rw [mem_relIdeal] at hf
    refine (iSup_le fun d ↦ ?_ : (⨆ d, relCyc x ν N' d)
      ≤ (Ideal.span (⋃ d, (relCyc x ν N' d : Set (MvPolynomial (Fin s) R)))).restrictScalars R) hf
    exact fun g hg ↦ Ideal.subset_span (Set.mem_iUnion.mpr ⟨d, hg⟩)
  · exact Set.iUnion_subset fun d g hg ↦
      (mem_relIdeal x ν N').mpr (Submodule.mem_iSup_of_mem d hg)

/-- Evaluation restricted to the homogeneous polynomials of degree `d`. -/
private noncomputable def evalCycHomog (d : ℕ) :
    ↥(MvPolynomial.homogeneousSubmodule (Fin s) R d) →ₗ[R]
      M ⧸ filt (Ideal.span (Set.range x)) N' d :=
  (evalCyc x ν N' d) ∘ₗ (MvPolynomial.homogeneousSubmodule (Fin s) R d).subtype

private lemma ker_evalCycHomog (d : ℕ) :
    LinearMap.ker (evalCycHomog x ν N' d)
      = Submodule.comap (MvPolynomial.homogeneousSubmodule (Fin s) R d).subtype
          (relCyc x ν N' d) := by
  rw [evalCycHomog, LinearMap.ker_comp, relCyc, Submodule.comap_inf,
    Submodule.comap_subtype_self, inf_top_eq]

private lemma range_evalCycHomog (d : ℕ) :
    LinearMap.range (evalCycHomog x ν N' d)
      = Submodule.map (filt (Ideal.span (Set.range x)) N' d).mkQ
          (filt (Ideal.span (Set.range x)) (Submodule.span R {ν} ⊔ N') d) := by
  rw [evalCycHomog, LinearMap.range_comp, Submodule.range_subtype, evalCyc,
    filt_sup_span_singleton, Submodule.map_sup, Submodule.map_comp,
    map_toSpanSingleton_homogeneousSubmodule]
  simp

/-- The length increment of the cyclic step is the length of a quotient of the homogeneous
polynomials of degree `d`. -/
private lemma length_subquotient_eq_length_quotient_relCyc (d : ℕ) :
    Module.length R (↥(filt (Ideal.span (Set.range x)) (Submodule.span R {ν} ⊔ N') d) ⧸
        (filt (Ideal.span (Set.range x)) N' d).submoduleOf
          (filt (Ideal.span (Set.range x)) (Submodule.span R {ν} ⊔ N') d))
      = Module.length R (↥(MvPolynomial.homogeneousSubmodule (Fin s) R d) ⧸
          Submodule.comap (MvPolynomial.homogeneousSubmodule (Fin s) R d).subtype
            (relCyc x ν N' d)) := by
  have e := (LinearMap.quotKerEquivRange (evalCycHomog x ν N' d)).length_eq
  rw [ker_evalCycHomog, range_evalCycHomog] at e
  exact (length_subquotient_eq_length_map_mkQ _ _).trans e.symm

end GradedPresentation

section ResiduePresentation

variable {R : Type*} [CommRing R] [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {s : ℕ} (x : Fin s → R) (ν : M) (N' : Submodule R M)

omit [IsLocalRing R] in
private lemma isHomogeneous_map {k : Type*} [CommRing k] (q : R →+* k) {d : ℕ}
    {f : MvPolynomial (Fin s) R} (hf : f.IsHomogeneous d) :
    (MvPolynomial.map q f).IsHomogeneous d := by
  intro α hα
  refine hf ?_
  rw [MvPolynomial.coeff_map] at hα
  exact fun h ↦ hα (by rw [h, map_zero])

omit [IsLocalRing R] in
private lemma map_homogeneousComponent {k : Type*} [CommRing k] (q : R →+* k) (d : ℕ)
    (f : MvPolynomial (Fin s) R) :
    MvPolynomial.map q (MvPolynomial.homogeneousComponent d f)
      = MvPolynomial.homogeneousComponent d (MvPolynomial.map q f) := by
  ext α
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent]
  split <;> simp

/-- Reduction of coefficients modulo `𝔪`, on the homogeneous polynomials of degree `d`. -/
private noncomputable def homogPart (d : ℕ) :
    ↥(MvPolynomial.homogeneousSubmodule (Fin s) R d) →ₗ[R]
      ↥(MvPolynomial.homogeneousSubmodule (Fin s) (IsLocalRing.ResidueField R) d) :=
  LinearMap.restrict
    (MvPolynomial.mapAlgHom (Algebra.ofId R (IsLocalRing.ResidueField R))).toLinearMap
    (q := (MvPolynomial.homogeneousSubmodule (Fin s) (IsLocalRing.ResidueField R) d
      ).restrictScalars R)
    (fun _ hf ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (isHomogeneous_map _ ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hf)))

private lemma homogPart_coe (d : ℕ) (f : ↥(MvPolynomial.homogeneousSubmodule (Fin s) R d)) :
    ((homogPart d f : ↥(MvPolynomial.homogeneousSubmodule (Fin s) (IsLocalRing.ResidueField R) d))
      : MvPolynomial (Fin s) (IsLocalRing.ResidueField R))
      = MvPolynomial.map (algebraMap R (IsLocalRing.ResidueField R))
        (f : MvPolynomial (Fin s) R) := rfl

private lemma homogPart_surjective (d : ℕ) :
    Function.Surjective (homogPart (R := R) (s := s) d) := by
  intro g
  obtain ⟨f, hf⟩ := MvPolynomial.map_surjective
    (algebraMap R (IsLocalRing.ResidueField R)) Ideal.Quotient.mk_surjective
    (g : MvPolynomial (Fin s) (IsLocalRing.ResidueField R))
  refine ⟨⟨MvPolynomial.homogeneousComponent d f,
    MvPolynomial.homogeneousComponent_mem d f⟩, Subtype.ext ?_⟩
  rw [homogPart_coe, map_homogeneousComponent, hf, MvPolynomial.homogeneousComponent_eq_self
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp g.2)]

/-- Because `𝔪 ν ⊆ N'`, a polynomial all of whose coefficients lie in `𝔪` is a relation. -/
private lemma mem_relIdeal_of_map_eq_zero
    (hmν : IsLocalRing.maximalIdeal R • Submodule.span R {ν} ≤ N')
    {f : MvPolynomial (Fin s) R}
    (hf : MvPolynomial.map (algebraMap R (IsLocalRing.ResidueField R)) f = 0) :
    f ∈ relIdeal x ν N' := by
  have hco : ∀ α, f.coeff α ∈ IsLocalRing.maximalIdeal R := by
    intro α
    have h0 : (algebraMap R (IsLocalRing.ResidueField R)) (f.coeff α) = 0 := by
      rw [← MvPolynomial.coeff_map, hf, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact (IsLocalRing.residue_eq_zero_iff _).mp h0
  rw [mem_relIdeal, ← MvPolynomial.sum_homogeneousComponent f]
  refine Submodule.sum_mem _ fun d _ ↦ Submodule.mem_iSup_of_mem d ?_
  rw [mem_relCyc]
  refine ⟨?_, MvPolynomial.homogeneousComponent_isHomogeneous d f⟩
  have hcod : ∀ α, (MvPolynomial.homogeneousComponent d f).coeff α
      ∈ IsLocalRing.maximalIdeal R := by
    intro α
    rw [MvPolynomial.coeff_homogeneousComponent]
    split
    · exact hco α
    · exact Submodule.zero_mem _
  have h1 := aeval_mem_mul_pow x (IsLocalRing.maximalIdeal R)
    (MvPolynomial.homogeneousComponent_isHomogeneous d f) hcod
  have h2 : ((IsLocalRing.maximalIdeal R) * (Ideal.span (Set.range x)) ^ d) • Submodule.span R {ν}
      ≤ filt (Ideal.span (Set.range x)) N' d := by
    rw [mul_comm, Submodule.mul_smul]
    exact le_trans (Submodule.smul_mono le_rfl hmν) le_sup_left
  exact h2 (Submodule.smul_mem_smul h1 (Submodule.mem_span_singleton_self ν))

/-- The ideal of relations, pushed to the residue field. -/
private noncomputable def relIdealRes :
    Ideal (MvPolynomial (Fin s) (IsLocalRing.ResidueField R)) :=
  Ideal.map (MvPolynomial.map (algebraMap R (IsLocalRing.ResidueField R))) (relIdeal x ν N')

private lemma relIdealRes_isHomogeneous :
    (relIdealRes x ν N').IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin s) (IsLocalRing.ResidueField R)) := by
  rw [relIdealRes, relIdeal_eq_span, Ideal.map_span]
  refine Ideal.homogeneous_span _ _ ?_
  rintro g ⟨f, hf, rfl⟩
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hf
  exact ⟨d, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (isHomogeneous_map _ ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hd.2))⟩

private lemma mem_relIdealRes_iff
    (hmν : IsLocalRing.maximalIdeal R • Submodule.span R {ν} ≤ N') {d : ℕ}
    {f : MvPolynomial (Fin s) R} (hhom : f.IsHomogeneous d) :
    MvPolynomial.map (algebraMap R (IsLocalRing.ResidueField R)) f ∈ relIdealRes x ν N'
      ↔ f ∈ relCyc x ν N' d := by
  refine ⟨fun h ↦ ?_, fun h ↦ Ideal.mem_map_of_mem _ ((mem_relIdeal x ν N').mpr
    (Submodule.mem_iSup_of_mem d h))⟩
  have hsurj : Function.Surjective
      (MvPolynomial.map (algebraMap R (IsLocalRing.ResidueField R)) (σ := Fin s)) :=
    MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have h1 : f ∈ Ideal.comap (MvPolynomial.map (algebraMap R (IsLocalRing.ResidueField R)))
      (relIdealRes x ν N') := h
  rw [relIdealRes, Ideal.comap_map_of_surjective _ hsurj] at h1
  have hker : Ideal.comap (MvPolynomial.map (algebraMap R (IsLocalRing.ResidueField R)))
      (⊥ : Ideal (MvPolynomial (Fin s) (IsLocalRing.ResidueField R))) ≤ relIdeal x ν N' :=
    fun g hg ↦ mem_relIdeal_of_map_eq_zero x ν N' hmν (by simpa using hg)
  rw [sup_eq_left.mpr hker] at h1
  exact mem_relCyc_of_mem_relIdeal x ν N' h1 hhom

/-- The degree-`d` piece of a homogeneous ideal, as a subspace of the degree-`d` homogeneous
polynomials. -/
private noncomputable def homogPiece
    (J : Ideal (MvPolynomial (Fin s) (IsLocalRing.ResidueField R))) (d : ℕ) :
    Submodule (IsLocalRing.ResidueField R)
      ↥(MvPolynomial.homogeneousSubmodule (Fin s) (IsLocalRing.ResidueField R) d) :=
  Submodule.comap
    (MvPolynomial.homogeneousSubmodule (Fin s) (IsLocalRing.ResidueField R) d).subtype
    (J.restrictScalars (IsLocalRing.ResidueField R))

private lemma finrank_quotient_homogPiece
    (J : Ideal (MvPolynomial (Fin s) (IsLocalRing.ResidueField R))) (d : ℕ) :
    Module.finrank (IsLocalRing.ResidueField R)
        (↥(MvPolynomial.homogeneousSubmodule (Fin s) (IsLocalRing.ResidueField R) d) ⧸
          homogPiece J d)
      = hilbertFunction J d := by
  have hfin : Module.Finite (IsLocalRing.ResidueField R)
      ↥(MvPolynomial.homogeneousSubmodule (Fin s) (IsLocalRing.ResidueField R) d) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg _ _ d)
  have hcomap : Submodule.comap
      (MvPolynomial.homogeneousSubmodule (Fin s) (IsLocalRing.ResidueField R) d).subtype
      ((J.restrictScalars (IsLocalRing.ResidueField R)) ⊓
        MvPolynomial.homogeneousSubmodule (Fin s) (IsLocalRing.ResidueField R) d)
      = homogPiece J d := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq, homogPiece]
  have hrank : Module.finrank (IsLocalRing.ResidueField R) ↥(homogPiece J d)
      = Module.finrank (IsLocalRing.ResidueField R)
        ↥((J.restrictScalars (IsLocalRing.ResidueField R)) ⊓
          MvPolynomial.homogeneousSubmodule (Fin s) (IsLocalRing.ResidueField R) d) := by
    rw [← hcomap]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq
  have hadd := Submodule.finrank_quotient_add_finrank (homogPiece J d)
  rw [hilbertFunction,
    gradedPieceI,
      gradedPieceS,
    ← hadd, hrank]
  lia

/-- The presentation of the degree-`d` piece over the residue field. -/
private noncomputable def evalRes (d : ℕ) :
    ↥(MvPolynomial.homogeneousSubmodule (Fin s) R d) →ₗ[R]
      (↥(MvPolynomial.homogeneousSubmodule (Fin s) (IsLocalRing.ResidueField R) d) ⧸
        homogPiece (relIdealRes x ν N') d) :=
  LinearMap.restrictScalars R (Submodule.mkQ (homogPiece (relIdealRes x ν N') d)) ∘ₗ homogPart d

private lemma evalRes_surjective (d : ℕ) : Function.Surjective (evalRes x ν N' d) :=
  (Submodule.mkQ_surjective _).comp (homogPart_surjective d)

private lemma ker_evalRes (hmν : IsLocalRing.maximalIdeal R • Submodule.span R {ν} ≤ N')
    (d : ℕ) : LinearMap.ker (evalRes x ν N' d)
      = Submodule.comap (MvPolynomial.homogeneousSubmodule (Fin s) R d).subtype
          (relCyc x ν N' d) := by
  ext f
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
  change (Submodule.mkQ (homogPiece (relIdealRes x ν N') d)) (homogPart d f) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, homogPiece, Submodule.mem_comap,
    Submodule.subtype_apply, Submodule.restrictScalars_mem, homogPart_coe]
  exact mem_relIdealRes_iff x ν N' hmν ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2)

/-- The length increment of the pair `(Rν + N', N')` at level `d` is the Hilbert function, in degree
`d`, of a homogeneous ideal of `k[X_1, …, X_s]`. -/
private lemma length_subquotient_eq_hilbertFunction
    (hmν : IsLocalRing.maximalIdeal R • Submodule.span R {ν} ≤ N') (d : ℕ) :
    Module.length R (↥(filt (Ideal.span (Set.range x)) (Submodule.span R {ν} ⊔ N') d) ⧸
        (filt (Ideal.span (Set.range x)) N' d).submoduleOf
          (filt (Ideal.span (Set.range x)) (Submodule.span R {ν} ⊔ N') d))
      = (hilbertFunction (relIdealRes x ν N') d : ℕ∞) := by
  have hfin : Module.Finite (IsLocalRing.ResidueField R)
      ↥(MvPolynomial.homogeneousSubmodule (Fin s) (IsLocalRing.ResidueField R) d) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg _ _ d)
  have hfin2 : Module.Finite (IsLocalRing.ResidueField R)
      (↥(MvPolynomial.homogeneousSubmodule (Fin s) (IsLocalRing.ResidueField R) d) ⧸
        homogPiece (relIdealRes x ν N') d) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hEq := (LinearMap.quotKerEquivOfSurjective (evalRes x ν N' d)
    (evalRes_surjective x ν N' d)).length_eq
  rw [ker_evalRes x ν N' hmν] at hEq
  rw [length_subquotient_eq_length_quotient_relCyc x ν N' d, hEq,
    Module.length_eq_of_surjective (R := IsLocalRing.ResidueField R) (S := R)
      Ideal.Quotient.mk_surjective, Module.length_eq_finrank, finrank_quotient_homogPiece]

end ResiduePresentation

section Local

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R}
  {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- For `I ^ (j + 1) M ⊆ B ⊆ A ⊆ M`, the length of `A / B` is the difference of the lengths of
`M / B` and `M / A`. -/
private lemma coe_length_submoduleOf (hI : I.radical = IsLocalRing.maximalIdeal R)
    {A B : Submodule R M} (hBA : B ≤ A) {j : ℕ} (hB : I ^ (j + 1) • (⊤ : Submodule R M) ≤ B) :
    ((Module.length R (↥A ⧸ B.submoduleOf A)).toNat : ℤ) = (len B : ℤ) - (len A : ℤ) := by
  have hkey := Module.length_quotient_eq_add_of_le hBA
  have hBtop : Module.length R (M ⧸ B) ≠ ⊤ :=
    ne_top_of_le_ne_top (DCAG.HilbertSamuel.charFn_ne_top hI M j)
      (Module.length_quotient_antitone hB)
  rw [hkey] at hBtop
  obtain ⟨hq, hA⟩ := WithTop.add_ne_top.mp hBtop
  rw [len, len, hkey, ENat.toNat_add hq hA, Nat.cast_add, add_sub_cancel_right,
    Submodule.submoduleOf]

private lemma lenIncr_eq_length (hI : I.radical = IsLocalRing.maximalIdeal R)
    {N N' : Submodule R M} (hle : N' ≤ N) (d : ℕ) :
    lenIncr I N N' d
      = ((Module.length R (↥(filt I N d) ⧸ (filt I N' d).submoduleOf (filt I N d))).toNat : ℤ) :=
  (coe_length_submoduleOf hI (filt_mono I hle d) (le_filt I N' d)).symm

private lemma coe_phi_eq_lenIncr (hI : I.radical = IsLocalRing.maximalIdeal R) {t : ℕ}
    (ht : IsLocalRing.maximalIdeal R ^ t ≤ I) (d : ℕ) :
    ((hilbertFn R I M d).toNat : ℤ)
      = lenIncr I ⊤ (IsLocalRing.maximalIdeal R ^ t • (⊤ : Submodule R M)) d := by
  rw [lenIncr, filt_top, filt_smul_top I ht]
  exact coe_length_submoduleOf hI (pow_succ_smul_top_le I d) (j := d) le_rfl

/-- The cyclic step for an ideal presented by a generating family: the length increment is the
Hilbert function of the homogeneous ideal `relIdealRes x ν N'` of `k[X_1, …, X_s]`, hence a
numerical polynomial by `isNumericalPolynomial_hilbertFunction`. -/
private lemma isNumericalPoly_lenIncr_cyclic_span {s : ℕ} (x : Fin s → R)
    (hx : (Ideal.span (Set.range x)).radical = IsLocalRing.maximalIdeal R) (ν : M)
    (N' : Submodule R M) (hmν : IsLocalRing.maximalIdeal R • Submodule.span R {ν} ≤ N') :
    IsNumericalPolynomial (lenIncr (Ideal.span (Set.range x)) (Submodule.span R {ν} ⊔ N') N') := by
  refine (isNumericalPolynomial_hilbertFunction (relIdealRes x ν N')
    (relIdealRes_isHomogeneous x ν N')).congr (.of_forall fun d ↦ ?_)
  rw [lenIncr_eq_length hx le_sup_right d, length_subquotient_eq_hilbertFunction x ν N' hmν d]
  simp

/-- If `N = Rν + N'` with `𝔪 ν ⊆ N'`, then `d ↦ ℓ(P N d / P N' d)` is a numerical polynomial. -/
private lemma isNumericalPoly_lenIncr_cyclic (hI : I.radical = IsLocalRing.maximalIdeal R) (ν : M)
    (N' : Submodule R M) (hmν : IsLocalRing.maximalIdeal R • Submodule.span R {ν} ≤ N') :
    IsNumericalPolynomial (lenIncr I (Submodule.span R {ν} ⊔ N') N') := by
  obtain ⟨s, x, hx⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  subst hx
  exact isNumericalPoly_lenIncr_cyclic_span x hI ν N' hmν

/-- If `𝔪 (span s + N') ⊆ N'`, then `d ↦ ℓ(P (span s + N') d / P N' d)` is a numerical polynomial:
refine by cyclic extensions, one generator at a time. -/
private lemma isNumericalPoly_lenIncr_of_finset (hI : I.radical = IsLocalRing.maximalIdeal R) :
    ∀ (s : Finset M) (N' : Submodule R M),
      IsLocalRing.maximalIdeal R • (Submodule.span R (s : Set M) ⊔ N') ≤ N' →
      IsNumericalPolynomial (lenIncr I (Submodule.span R (s : Set M) ⊔ N') N') := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
    intro N' _
    have h0 : Submodule.span R ((∅ : Finset M) : Set M) ⊔ N' = N' := by simp
    rw [h0]
    exact isNumericalPoly_lenIncr_self I N'
  | insert a s _ ih =>
    intro N' hsm
    have hins : Submodule.span R ((insert a s : Finset M) : Set M) ⊔ N'
        = Submodule.span R {a} ⊔ (Submodule.span R (s : Set M) ⊔ N') := by
      rw [Finset.coe_insert, Submodule.span_insert, sup_assoc]
    rw [hins] at hsm ⊢
    have hmono : Submodule.span R (s : Set M) ⊔ N'
        ≤ Submodule.span R {a} ⊔ (Submodule.span R (s : Set M) ⊔ N') := le_sup_right
    have h1 : IsNumericalPolynomial
        (lenIncr I (Submodule.span R {a} ⊔ (Submodule.span R (s : Set M) ⊔ N'))
          (Submodule.span R (s : Set M) ⊔ N')) :=
      isNumericalPoly_lenIncr_cyclic hI a _ (by
        have hla : IsLocalRing.maximalIdeal R • Submodule.span R ({a} : Set M)
            ≤ IsLocalRing.maximalIdeal R • (Submodule.span R ({a} : Set M) ⊔
              (Submodule.span R (s : Set M) ⊔ N')) := Submodule.smul_mono le_rfl le_sup_left
        exact ((hla.trans hsm).trans le_sup_right))
    have h2 : IsNumericalPolynomial (lenIncr I (Submodule.span R (s : Set M) ⊔ N') N') :=
      ih N' ((Submodule.smul_mono le_rfl hmono).trans hsm)
    exact isNumericalPoly_lenIncr_trans I h1 h2

private lemma isNumericalPoly_lenIncr_step (hI : I.radical = IsLocalRing.maximalIdeal R)
    (N N' : Submodule R M) (hle : N' ≤ N)
    (h : IsLocalRing.maximalIdeal R • N ≤ N') : IsNumericalPolynomial (lenIncr I N N') := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian N
  have hsplit : Submodule.span R (s : Set M) ⊔ N' = N := by
    rw [hs]; exact sup_eq_left.mpr hle
  have hmain := isNumericalPoly_lenIncr_of_finset hI s N' (by rw [hsplit]; exact h)
  rwa [hsplit] at hmain

/-- The general step, by induction on `t`: if `𝔪 ^ t N ⊆ N' ⊆ N` then `d ↦ ℓ(P N d / P N' d)` is a
numerical polynomial. -/
private lemma isNumericalPoly_lenIncr (hI : I.radical = IsLocalRing.maximalIdeal R) :
    ∀ (t : ℕ) (N N' : Submodule R M), N' ≤ N → IsLocalRing.maximalIdeal R ^ t • N ≤ N' →
      IsNumericalPolynomial (lenIncr I N N') := by
  intro t
  induction t with
  | zero =>
    intro N N' hle h
    rw [pow_zero, Submodule.one_smul] at h
    have : N = N' := le_antisymm h hle
    subst this
    exact isNumericalPoly_lenIncr_self I N
  | succ t ih =>
    intro N N' hle h
    set N'' := IsLocalRing.maximalIdeal R • N ⊔ N' with hN''
    have hle1 : N'' ≤ N := sup_le Submodule.smul_le_right hle
    have hle2 : N' ≤ N'' := le_sup_right
    have h1 : IsNumericalPolynomial (lenIncr I N N'') :=
      isNumericalPoly_lenIncr_step hI N N'' hle1 le_sup_left
    have h2 : IsNumericalPolynomial (lenIncr I N'' N') := by
      refine ih N'' N' hle2 ?_
      rw [hN'', Submodule.smul_sup]
      refine sup_le ?_ (Submodule.smul_le_right.trans le_rfl)
      rw [← Submodule.mul_smul, ← pow_succ]
      exact h
    exact isNumericalPoly_lenIncr_trans I h1 h2

private theorem isNumericalPoly_hilbertFn (hI : I.radical = IsLocalRing.maximalIdeal R) :
    IsNumericalPolynomial fun n ↦ ((hilbertFn R I M n).toNat : ℤ) := by
  obtain ⟨t, ht⟩ := Ideal.exists_pow_le_of_le_radical_of_fg_radical
    (I := IsLocalRing.maximalIdeal R) (J := I) (by rw [hI])
    (by rw [hI]; exact IsNoetherian.noetherian _)
  exact (isNumericalPoly_lenIncr hI t ⊤ (IsLocalRing.maximalIdeal R ^ t • ⊤) le_top le_rfl).congr
    (.of_forall fun d ↦ coe_phi_eq_lenIncr hI ht d)

/-- The function `χ_{I,M}(n) = length_R(M/I^{n+1}M)` is a numerical polynomial ([Stacks, Tag 00K8]),
since its differences `φ_{I,M}(n) = length_R(IⁿM/I^{n+1}M)` form a numerical polynomial. -/
private theorem isNumericalPoly_charFn (hI : I.radical = IsLocalRing.maximalIdeal R) :
    IsNumericalPolynomial fun n ↦ ((charFn R I M n).toNat : ℤ) := by
  refine isNumericalPolynomial_of_difference _ ((isNumericalPoly_hilbertFn hI (M := M)).congr
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [DCAG.HilbertSamuel.charFn_succ,
    ENat.toNat_add (hilbertFn_ne_top hI M _) (DCAG.HilbertSamuel.charFn_ne_top hI M m)]

end Local

/-- Let `I` be an ideal of definition of a Noetherian local ring and let `M` be a finite module. The
functions `n ↦ length_R (I ^ n • M / I ^ (n + 1) • M)` and `n ↦ length_R (M / I ^ (n + 1) • M)` are
finite and for large `n` equal to integer combinations of the binomial coefficients
`n choose 0, …, n choose r`. See also [EGA, 0 16.2.1]. -/
@[stacks 00K8]
theorem _root_.Ideal.exists_eventually_length_quotient_smul_pow_eq_sum_choose_mul
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R)
    (hI : I.radical = IsLocalRing.maximalIdeal R)
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (r : ℕ) (a b : ℕ → ℤ), ∀ᶠ n : ℕ in Filter.atTop,
      (∃ p : ℕ, Module.length R (↥(I ^ n • (⊤ : Submodule R M)) ⧸
            (I ^ (n + 1) • (⊤ : Submodule R M)).submoduleOf (I ^ n • ⊤)) = p ∧
          (p : ℤ) = ∑ i ∈ Finset.range (r + 1), (n.choose i : ℤ) * a i) ∧
      (∃ q : ℕ, Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M))) = q ∧
          (q : ℤ) = ∑ i ∈ Finset.range (r + 1), (n.choose i : ℤ) * b i) := by
  obtain ⟨r₁, h₁⟩ := (isNumericalPoly_hilbertFn hI (M := M)).exists_forall_ge
  obtain ⟨r₂, h₂⟩ := (isNumericalPoly_charFn hI (M := M)).exists_forall_ge
  obtain ⟨a, ha⟩ := h₁ _ (le_max_left r₁ r₂)
  obtain ⟨b, hb⟩ := h₂ _ (le_max_right r₁ r₂)
  refine ⟨max r₁ r₂, a, b, ?_⟩
  filter_upwards [ha, hb] with n hna hnb
  exact ⟨⟨_, (ENat.natCast_toNat (hilbertFn_ne_top hI M n)).symm, hna⟩,
    ⟨_, (ENat.natCast_toNat (DCAG.HilbertSamuel.charFn_ne_top hI M n)).symm, hnb⟩⟩

end DCAG.HilbertFunction.NumericalPoly
