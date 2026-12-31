/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DirectSum
public import Preliminaries.DifferentialGradedAlgebra.CohomologicalRegrading
public import Preliminaries.DividedPowerAlgebra.TateResolution.DividedPowerPred
public import Preliminaries.DividedPowerAlgebra.TateResolution.StandardBasis

/-!
# The partial derivatives of a graded divided power polynomial algebra

The value of a Γ-derivation `ϑ` with $\vartheta(x_j)=u_j$ at a normal Γ-monomial is
$$\vartheta\bigl(x_1^{(i_1)}\cdots x_q^{(i_q)}\bigr)=\sum_j(-1)^{s_{j-1}}x_1^{(i_1)}\cdots
u_jx_j^{(i_j-1)}\cdots x_q^{(i_q)}$$ ([Avr98, Remark 6.2.2]).  With $u_j$ moved to the front this is
$\sum_ju_j\cdot\partial_j$, where
$$\partial_j\bigl(x_1^{(i_1)}\cdots x_q^{(i_q)}\bigr)=(-1)^{|x_j|(i_1|x_1|+\cdots+i_{j-1}|x_{j-1}|)}
x_1^{(i_1)}\cdots x_j^{(i_j-1)}\cdots x_q^{(i_q)}.$$
This file defines the maps $\partial_j$ on the standard basis by this formula, extends them by
`P`-linearity, and checks the Leibniz rule on products of normal monomials.

## Main definitions

* `…GradedDividedPowerPolynomial.partialDerivative`: the family of the maps $\partial_j$.

## Main results

* `…partialDerivative_monomial_mul`: the value at $x^{(\nu)}\cdot p$.
* `…partialDerivative_mul`: the Leibniz rule
  $\partial_j(ab)=\partial_j(a)b+(-1)^{|a||x_j|}a\,\partial_j(b)$.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Remark 6.2.2.

## Tags

divided powers, normal monomial, derivation, Leibniz rule
-/

@[expose] public section

universe u v w

namespace DividedPowers.TateResolution.GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [Ring P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} {G : GradedDividedPowerPolynomial 𝒜 γ ι}
  [LinearOrder G.Variable] {j : G.Variable}

/-- The value of $\partial_j$ at the normal monomial $x^{(\nu)}$. -/
noncomputable def monomialDerivative (ν : G.Variable →₀ ℕ) (j : G.Variable) : A :=
  (-1 : R) ^ (G.varDegree j * G.weight (ν.filter (· < j))) •
    (G.monomial (ν.filter (· < j)) * G.variablePowerPred j (ν j) * G.monomial (ν.filter (j < ·)))

/-- The partial derivative $\partial_j$ vanishes at a normal monomial in which the variable $x_j$
does not occur. -/
theorem monomialDerivative_of_apply_eq_zero {ν : G.Variable →₀ ℕ} (h : ν j = 0) :
    monomialDerivative ν j = 0 := by
  rw [monomialDerivative, h, variablePowerPred_zero, mul_zero, zero_mul, smul_zero]

variable (G) in
/-- **The partial derivatives** $\partial_j$ of `P⟨X⟩`: the linear map $a\mapsto(\partial_ja)_j$
given on the standard basis by the formula of `monomialDerivative` and extended by `P`-linearity. -/
noncomputable def partialDerivative : A →ₗ[R] (G.Variable →₀ A) :=
  Finsupp.lsum R (fun ν : G.Variable →₀ ℕ ↦ ∑ j ∈ ν.support, Finsupp.lsingle j ∘ₗ
    LinearMap.mulLeft R (monomialDerivative ν j) ∘ₗ ι.toLinearMap) ∘ₗ G.standardCoeffs

/-- The partial derivatives of $x^{(\nu)}\cdot p$, for a normal monomial $x^{(\nu)}$. -/
theorem partialDerivative_monomial_mul {ν : G.Variable →₀ ℕ} (hν : G.IsAdmissible ν) (p : P)
    (j : G.Variable) :
    G.partialDerivative (G.monomial ν * ι p) j = monomialDerivative ν j * ι p := by
  classical
  rw [partialDerivative, LinearMap.comp_apply, standardCoeffs_monomial_mul hν,
    Finsupp.lsum_single, LinearMap.sum_apply, Finsupp.finsetSum_apply]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.single_apply,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
  rw [Finset.sum_ite_eq' ν.support j]
  split_ifs with h
  · rfl
  · rw [monomialDerivative_of_apply_eq_zero (Finsupp.notMem_support_iff.1 h), zero_mul]

/-- The derivative $\partial_j$ of $b\,x_j^{(k)}c$, for `b` homogeneous of degree `n` in variables
below $x_j$ and `c` in variables above $x_j$. -/
theorem partialDerivative_mul_variablePower_mul {S T : Finset G.Variable} {n m k : ℕ} {b c : A}
    (hS : ∀ i ∈ S, i < j) (hT : ∀ i ∈ T, j < i) (hb : b ∈ G.stageGrade S n)
    (hc : c ∈ G.stageGrade T m) (hk : Odd (G.varDegree j) → k ≤ 1) :
    G.partialDerivative (b * G.variablePower j k * c) j =
      (-1 : R) ^ (G.varDegree j * n) • (b * G.variablePowerPred j k * c) := by
  obtain ⟨f, hf, rfl⟩ := mem_repSubmodule_iff.1 (stageGrade_le_repSubmodule S n hb)
  obtain ⟨g, hg, rfl⟩ := mem_repSubmodule_iff.1 (stageGrade_le_repSubmodule T m hc)
  simp only [monomialSumMap_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum, map_sum,
    Finsupp.finsetSum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun δ hδ ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
  have hβ' (i : G.Variable) (hi : i ∈ β.support) : i < j := hS i ((hf β hβ).2.2 hi)
  have hδ' (i : G.Variable) (hi : i ∈ δ.support) : j < i := hT i ((hg δ hδ).2.2 hi)
  have hcomm (z : A) : G.monomial β * ι (f β) * z * (G.monomial δ * ι (g δ)) =
      G.monomial β * z * G.monomial δ * ι (f β * g δ) := by
    rw [mul_assoc (G.monomial β), G.coefficient_mul_comm, map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (ι (f β)), G.coefficient_mul_comm, mul_assoc]
  have hβj : β j = 0 := Finsupp.notMem_support_iff.1 fun h ↦ (hβ' j h).false
  have hδj : δ j = 0 := Finsupp.notMem_support_iff.1 fun h ↦ (hδ' j h).false
  have hadm : G.IsAdmissible (β + Finsupp.single j k + δ) := fun i hi ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · have : δ i = 0 := Finsupp.notMem_support_iff.1 fun h' ↦ (hδ' i h').not_gt h
      simpa [this, Finsupp.single_eq_of_ne h.ne] using (hf β hβ).1 i hi
    · simpa [hβj, hδj] using hk hi
    · have : β i = 0 := Finsupp.notMem_support_iff.1 fun h' ↦ (hβ' i h').not_gt h
      simpa [this, Finsupp.single_eq_of_ne h.ne'] using (hg δ hδ).1 i hi
  rw [hcomm, hcomm, monomial_mul_variablePower_mul_monomial hβ' hδ',
    partialDerivative_monomial_mul hadm, monomialDerivative,
    Finsupp.filter_lt_add_single_add hβ' hδ', Finsupp.filter_gt_add_single_add hβ' hδ',
    (hf β hβ).2.1, smul_mul_assoc]
  simp [hβj, hδj]

omit [GradedAlgebra 𝒜] in
/-- The product of $b\,z\,c$ and $b'z'c'$, for `c` and `b'` homogeneous and with the signs
$(-1)^{e_1}$, $(-1)^{e_2}$ of the commutation of `z` with `b'` and of `c` with `z'`. -/
private theorem mul_mul_mul_eq_neg_one_pow_smul {b c b' c' z z' : A} {κ β' e₁ e₂ : ℕ} (hc : c ∈ 𝒜 κ)
    (hb' : b' ∈ 𝒜 β') (h₁ : z * b' = (-1 : R) ^ e₁ • (b' * z))
    (h₂ : c * z' = (-1 : R) ^ e₂ • (z' * c)) :
    b * z * c * (b' * z' * c') =
      (-1 : R) ^ (κ * β' + e₁ + e₂) • (b * b' * (z * z') * (c * c')) := by
  have h : z * c * (b' * z') = (-1 : R) ^ (κ * β' + e₁ + e₂) • (b' * (z * z') * c) := by
    calc z * c * (b' * z') = z * (c * b') * z' := by simp only [mul_assoc]
      _ = (-1 : R) ^ (κ * β') • (z * b' * (c * z')) := by
        rw [IsStrictlyGradedComm.graded_comm hc hb', mul_smul_comm, smul_mul_assoc]
        simp only [mul_assoc]
      _ = _ := by
        rw [h₁, h₂, smul_mul_smul_comm, smul_smul, ← pow_add, ← pow_add, Nat.add_assoc]
        simp only [mul_assoc]
  calc b * z * c * (b' * z' * c') = b * (z * c * (b' * z')) * c' := by simp only [mul_assoc]
    _ = _ := by
      rw [h, mul_smul_comm, smul_mul_assoc]
      simp only [mul_assoc]

omit [LinearOrder G.Variable] in
private theorem mul_mem_stageGrade_union [DecidableEq G.Variable] {S T : Finset G.Variable}
    {m n : ℕ} {a b : A} (ha : a ∈ G.stageGrade S m) (hb : b ∈ G.stageGrade T n) :
    a * b ∈ G.stageGrade (S ∪ T) (m + n) :=
  ⟨SetLike.mul_mem_graded ha.1 hb.1, mul_mem (G.stage_mono Finset.subset_union_left ha.2)
    (G.stage_mono Finset.subset_union_right hb.2)⟩

omit [LinearOrder G.Variable] in
private theorem mul_variablePowerPred_comm {κ l : ℕ} {c : A} (hl : Odd (G.varDegree j) → l ≤ 1)
    (hc : c ∈ 𝒜 κ) : c * G.variablePowerPred j l =
      (-1 : R) ^ ((l + 1) * G.varDegree j * κ) • (G.variablePowerPred j l * c) := by
  rw [variablePowerPred_mul_comm hl hc, smul_smul, ← pow_add, (Even.add_self _).neg_one_pow,
    one_smul]

/-- The sign of the second term of the Leibniz rule, up to an even exponent. -/
private theorem neg_one_pow_leibniz_exponent {R : Type*} [CommRing R] (β κ β' k l d : ℕ) :
    (-1 : R) ^ ((β + k * d + κ) * d + d * β' + (κ * β' + k * d * β' + (l + 1) * d * κ)) =
      (-1) ^ (κ * β' + k * d * β' + κ * (l * d) + d * (β + β') + k * d * d) := by
  have h : (β + k * d + κ) * d + d * β' + (κ * β' + k * d * β' + (l + 1) * d * κ) =
      κ * β' + k * d * β' + κ * (l * d) + d * (β + β') + k * d * d + 2 * (κ * d) := by ring
  rw [h, pow_add _ _ (2 * _), (even_two_mul _).neg_one_pow, mul_one]

/-- The Leibniz rule of $\partial_j$ for the product of $b\,x_j^{(k)}c$ and $b'x_j^{(l)}c'$, for
`b`, `b'` in variables below and `c`, `c'` in variables above $x_j$. -/
theorem partialDerivative_mul_of_stageGrade {S T S' T' : Finset G.Variable}
    {β κ β' κ' k l : ℕ} {b c b' c' : A} (hS : ∀ i ∈ S, i < j) (hT : ∀ i ∈ T, j < i)
    (hS' : ∀ i ∈ S', i < j) (hT' : ∀ i ∈ T', j < i) (hb : b ∈ G.stageGrade S β)
    (hc : c ∈ G.stageGrade T κ) (hb' : b' ∈ G.stageGrade S' β') (hc' : c' ∈ G.stageGrade T' κ')
    (hk : Odd (G.varDegree j) → k ≤ 1) (hl : Odd (G.varDegree j) → l ≤ 1) :
    G.partialDerivative (b * G.variablePower j k * c * (b' * G.variablePower j l * c')) j =
      G.partialDerivative (b * G.variablePower j k * c) j * (b' * G.variablePower j l * c') +
        (-1 : R) ^ ((β + k * G.varDegree j + κ) * G.varDegree j) •
          (b * G.variablePower j k * c *
            G.partialDerivative (b' * G.variablePower j l * c') j) := by
  classical
  obtain ⟨N, m, hm, hmul, hpred⟩ := exists_variablePower_mul_variablePower j hk hl
  have hkl := G.variablePower_mem_grade j k hk
  have hll := G.variablePower_mem_grade j l hl
  have hbb := mul_mem_stageGrade_union hb hb'
  have hcc := mul_mem_stageGrade_union hc hc'
  have hL : G.partialDerivative
      (b * G.variablePower j k * c * (b' * G.variablePower j l * c')) j =
        (-1 : R) ^ (κ * β' + k * G.varDegree j * β' + κ * (l * G.varDegree j) +
          G.varDegree j * (β + β')) • (b * b' * (N • G.variablePowerPred j m) * (c * c')) := by
    rw [mul_mul_mul_eq_neg_one_pow_smul hc.1 hb'.1 (IsStrictlyGradedComm.graded_comm hkl hb'.1)
        (IsStrictlyGradedComm.graded_comm hc.1 hll), hmul, mul_smul_comm, smul_mul_assoc, map_smul,
      map_nsmul, Finsupp.smul_apply, Finsupp.smul_apply, partialDerivative_mul_variablePower_mul
        (fun i hi ↦ (Finset.mem_union.1 hi).elim (hS i) (hS' i))
        (fun i hi ↦ (Finset.mem_union.1 hi).elim (hT i) (hT' i)) hbb hcc hm, smul_comm N, smul_smul,
      ← pow_add, mul_smul_comm, smul_mul_assoc]
  have hR₁ := mul_mul_mul_eq_neg_one_pow_smul (b := b) (c' := c') hc.1 hb'.1
    (variablePowerPred_mul_comm hk hb'.1) (IsStrictlyGradedComm.graded_comm hc.1 hll)
  have hR₂ := mul_mul_mul_eq_neg_one_pow_smul (b := b) (c' := c') hc.1 hb'.1
    (IsStrictlyGradedComm.graded_comm hkl hb'.1) (mul_variablePowerPred_comm hl hc.1)
  rw [hL, hpred, partialDerivative_mul_variablePower_mul hS hT hb hc hk,
    partialDerivative_mul_variablePower_mul hS' hT' hb' hc' hl, smul_mul_assoc,
    mul_smul_comm (_ ^ (G.varDegree j * β')), hR₁, hR₂, mul_add (b * b'), add_mul _ _ (c * c'),
    smul_add, mul_smul_comm, smul_mul_assoc,
    smul_smul, smul_smul, smul_smul, smul_smul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have h₁ : κ * β' + k * G.varDegree j * β' + κ * (l * G.varDegree j) +
      G.varDegree j * (β + β') = G.varDegree j * β +
        (κ * β' + (k + 1) * G.varDegree j * β' + κ * (l * G.varDegree j)) := by ring
  rw [neg_one_pow_leibniz_exponent, h₁]

/-- **The Leibniz rule on products of normal monomials**: the Leibniz rule of $\partial_j$ for
$x^{(\nu)}\cdot p$ and $x^{(\mu)}\cdot q$. -/
theorem partialDerivative_monomial_mul_monomial {ν μ : G.Variable →₀ ℕ} (hν : G.IsAdmissible ν)
    (hμ : G.IsAdmissible μ) (p q : P) (j : G.Variable) :
    G.partialDerivative (G.monomial ν * ι p * (G.monomial μ * ι q)) j =
      G.partialDerivative (G.monomial ν * ι p) j * (G.monomial μ * ι q) +
        (-1 : R) ^ (G.weight ν * G.varDegree j) •
          (G.monomial ν * ι p * G.partialDerivative (G.monomial μ * ι q) j) := by
  have hlt (ν : G.Variable →₀ ℕ) : ∀ i ∈ (ν.filter (· < j)).support, i < j := fun i hi ↦ by
    by_contra h
    exact Finsupp.mem_support_iff.1 hi (Finsupp.filter_apply_neg _ ν h)
  have hgt (ν : G.Variable →₀ ℕ) : ∀ i ∈ (ν.filter (j < ·)).support, j < i := fun i hi ↦ by
    by_contra h
    exact Finsupp.mem_support_iff.1 hi (Finsupp.filter_apply_neg _ ν h)
  have hb {ν : G.Variable →₀ ℕ} (h : G.IsAdmissible ν) : G.monomial (ν.filter (· < j)) ∈
      G.stageGrade (ν.filter (· < j)).support (G.weight (ν.filter (· < j))) :=
    ⟨monomial_mem_grade (h.filter _), monomial_mem_stage subset_rfl⟩
  have hc {ν : G.Variable →₀ ℕ} (h : G.IsAdmissible ν) (p : P) :
      G.monomial (ν.filter (j < ·)) * ι p ∈
        G.stageGrade (ν.filter (j < ·)).support (G.weight (ν.filter (j < ·))) := by
    have h' := SetLike.mul_mem_graded (monomial_mem_grade (h.filter (j < ·))) (G.coefficient_mem p)
    exact ⟨by rwa [add_zero] at h',
      mul_mem (monomial_mem_stage subset_rfl) (G.coeff_mem_stage _ p)⟩
  rw [G.weight_eq_filter_add ν j, monomial_eq_filter_mul ν j, monomial_eq_filter_mul μ j,
    mul_assoc _ _ (ι p), mul_assoc _ _ (ι q)]
  exact partialDerivative_mul_of_stageGrade (hlt ν) (hgt ν) (hlt μ) (hgt μ) (hb hν) (hc hν p)
    (hb hμ) (hc hμ q) (hν j) (hμ j)

/-- **The Leibniz rule** $\partial_j(ab)=\partial_j(a)\,b+(-1)^{|a||x_j|}a\,\partial_j(b)$, for `a`
homogeneous. -/
theorem partialDerivative_mul {m : ℕ} {a : A} (ha : a ∈ 𝒜 m) (b : A) (j : G.Variable) :
    G.partialDerivative (a * b) j = G.partialDerivative a j * b +
      (-1 : R) ^ (m * G.varDegree j) • (a * G.partialDerivative b j) := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add b c hb hc =>
    rw [mul_add, map_add, Finsupp.add_apply, hb, hc, map_add, Finsupp.add_apply, mul_add, mul_add,
      smul_add]
    abel
  | @homogeneous n b =>
    obtain ⟨b, hb⟩ := b
    obtain ⟨f, hf, rfl⟩ := G.exists_monomialSumMap_eq m ha
    obtain ⟨g, hg, rfl⟩ := G.exists_monomialSumMap_eq n hb
    simp only [monomialSumMap_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum, map_sum,
      Finsupp.finsetSum_apply, Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    rw [partialDerivative_monomial_mul_monomial (hf ν hν).1 (hg μ hμ).1, (hf ν hν).2]

/-- The map $\partial_j$ lowers homological degrees by $|x_j|$. -/
theorem partialDerivative_mem {m : ℕ} {a : A} (ha : a ∈ 𝒜 m) (j : G.Variable) :
    G.partialDerivative a j ∈ cohomologicalGrade 𝒜 (-(m : ℤ) + G.varDegree j) := by
  obtain ⟨f, hf, rfl⟩ := G.exists_monomialSumMap_eq m ha
  simp only [monomialSumMap_apply, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Submodule.sum_mem _ fun ν hν ↦ ?_
  obtain ⟨hν, hw⟩ := hf ν hν
  rw [partialDerivative_monomial_mul hν]
  rcases hk : ν j with _ | k
  · rw [monomialDerivative_of_apply_eq_zero hk, zero_mul]
    exact zero_mem _
  · have hk' : Odd (G.varDegree j) → k ≤ 1 := fun h ↦ by
      have := hν j h
      lia
    have hm : m = G.weight (ν.filter (· < j)) + k * G.varDegree j +
        G.weight (ν.filter (j < ·)) + G.varDegree j := by
      rw [← hw, G.weight_eq_filter_add ν j, hk]
      ring
    rw [show -(m : ℤ) + G.varDegree j = -((G.weight (ν.filter (· < j)) + k * G.varDegree j +
        G.weight (ν.filter (j < ·)) : ℕ) : ℤ) by rw [hm]; push_cast; ring,
      cohomologicalGrade_neg_natCast, monomialDerivative, hk, variablePowerPred_succ,
      smul_mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.mul_mem_graded
      (monomial_mem_grade (hν.filter _)) (G.variablePower_mem_grade j k hk'))
      (monomial_mem_grade (hν.filter (j < ·)))) (G.coefficient_mem (f ν))

/-- The partial derivatives vanish on the coefficients. -/
@[simp]
theorem partialDerivative_coefficient (p : P) : G.partialDerivative (ι p) = 0 := by
  ext j
  have h := partialDerivative_monomial_mul G.isAdmissible_zero p j
  rwa [monomial_zero, one_mul, monomialDerivative_of_apply_eq_zero rfl, zero_mul] at h

/-- The partial derivatives of the powers of a variable: $\partial_j(x_j^{(k)})=x_j^{(k-1)}$ and
$\partial_i(x_j^{(k)})=0$ for $i\ne j$. -/
theorem partialDerivative_variablePower (j : G.Variable) {k : ℕ}
    (hk : Odd (G.varDegree j) → k ≤ 1) :
    G.partialDerivative (G.variablePower j k) = Finsupp.single j (G.variablePowerPred j k) := by
  ext i
  have hadm : G.IsAdmissible (Finsupp.single j k) := by
    simpa using G.isAdmissible_zero.add_single (j := j) rfl hk
  have hX : G.monomial (Finsupp.single j k) = G.variablePower j k := by
    simpa using monomial_single_add (G := G) (j := j) (ν := 0) (by simp) k
  have h := partialDerivative_monomial_mul hadm 1 i
  rw [map_one, mul_one, mul_one, hX] at h
  rw [h]
  rcases eq_or_ne j i with rfl | hij
  · rw [Finsupp.single_eq_same, monomialDerivative,
      Finsupp.filter_single_of_neg (· < j) (lt_irrefl j),
      Finsupp.filter_single_of_neg (j < ·) (lt_irrefl j)]
    simp
  · rw [Finsupp.single_eq_of_ne hij.symm, monomialDerivative_of_apply_eq_zero
      (Finsupp.single_eq_of_ne hij.symm)]

end DividedPowers.TateResolution.GradedDividedPowerPolynomial
