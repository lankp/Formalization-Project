/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.GammaDerivationSubmodule
public import Preliminaries.Tags.Attribute

/-!
# The values of a Γ-derivation on the normal Γ-monomials

A Γ-derivation `ϑ` on a graded divided power polynomial algebra $P\langle X\rangle$ is determined by
its values on the variables. This file computes the value of `ϑ` on a normal Γ-monomial
$x_1^{(i_1)}\cdots x_q^{(i_q)}$: it is the sum over `j` of the monomials with $x_j^{(i_j)}$ replaced
by $\vartheta(x_j)x_j^{(i_j-1)}$, with signs ([Avr98, Remark 6.2.2]).

## Main results

* `…IsGammaDerivation.map_list_prod`: the Leibniz rule for a product of homogeneous elements.
* `…IsGammaDerivation.map_variablePower`: $\vartheta(x^{(i)})=\vartheta(x)x^{(i-1)}$.
* `…IsGammaDerivation.map_monomial`: the formula for a normal Γ-monomial.

## Implementation notes

The conventions are those of the module docstring of `GammaDerivation`: the left action is
$b\cdot v=(-1)^{|b||v|}v\cdot b$ (`leftSMul`).

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Remark 6.2.2.

## Tags

divided powers, derivation, normal monomial, Leibniz rule
-/

public section

universe u v w t

namespace DividedPowers.TateResolution

section LeftAction

variable {R : Type u} {A : Type w} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]
  {M : Type t} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]

omit [IsScalarTower R Aᵐᵒᵖ M] in
/-- The left action of `1` is the identity. -/
theorem one_leftSMul (v : M) : leftSMul 𝒜 ℳ 1 v = v := by
  induction v using DirectSum.Decomposition.inductionOn ℳ with
  | zero => rw [leftSMul_of_mem 𝒜 1 (ℳ 0).zero_mem, smul_zero]
  | add v v' hv hv' => rw [leftSMul_add, hv, hv']
  | @homogeneous p v => rw [leftSMul_of_mem 𝒜 1 v.2, map_one, MulOpposite.op_one, one_smul]

/-- The left action is associative: $(ab)\cdot v=a\cdot(b\cdot v)$ for homogeneous `b`. -/
theorem mul_leftSMul [IsStrictlyGradedComm 𝒜]
    (hℳ : ∀ (p : ℤ) (i : ℕ) (v : M) (a : A), v ∈ ℳ p → a ∈ 𝒜 i →
      MulOpposite.op a • v ∈ ℳ (p - i)) (a : A) {i : ℕ} {b : A} (hb : b ∈ 𝒜 i) (v : M) :
    leftSMul 𝒜 ℳ (a * b) v = leftSMul 𝒜 ℳ a (leftSMul 𝒜 ℳ b v) := by
  induction v using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp only [← leftSMulLinear_apply, map_zero]
  | add v v' hv hv' => rw [leftSMul_add, hv, hv', leftSMul_add, leftSMul_add]
  | @homogeneous p v =>
    have hσb := signRingHom_mem 𝒜 p.natAbs i hb
    rw [leftSMul_of_mem 𝒜 _ v.2, leftSMul_of_mem 𝒜 b v.2,
      leftSMul_of_mem 𝒜 a (hℳ p i v _ v.2 hσb), smul_smul, ← MulOpposite.op_mul,
      mul_eq_signRingHom_mul hσb, map_mul,
      signRingHom_signRingHom_of_even 𝒜 (c := p.natAbs) ?_ a]
    simp only [Nat.even_add, Int.natAbs_even, Int.even_sub, Int.even_coe_nat]
    tauto

end LeftAction

namespace GradedDividedPowerPolynomial.IsGammaDerivation

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [Ring P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} {G : GradedDividedPowerPolynomial 𝒜 γ ι}
  {M : Type w} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ] {e : ℤ} {ϑ : A →ₗ[R] M}

/-- **The Leibniz rule for a product of homogeneous elements** $b_1\cdots b_q$: for a Γ-derivation
`ϑ`, $\vartheta(b_1\cdots b_q)=\sum_j(-1)^{|\vartheta|(|b_1|+\cdots+|b_{j-1}|)}
b_1\cdots b_{j-1}\,\vartheta(b_j)\,b_{j+1}\cdots b_q$. -/
theorem map_list_prod (hℳ : ∀ (p : ℤ) (i : ℕ) (v : M) (a : A), v ∈ ℳ p → a ∈ 𝒜 i →
      MulOpposite.op a • v ∈ ℳ (p - i)) (h : G.IsGammaDerivation ℳ e ϑ) {κ : Type*} {f : κ → A}
    {w : κ → ℕ} (L : List κ) (hf : ∀ i ∈ L, f i ∈ 𝒜 (w i)) :
    ϑ (L.map f).prod = ∑ k : Fin L.length,
      (-1 : R) ^ (e.natAbs * ((L.take k).map w).sum) •
        (MulOpposite.op ((L.drop (k + 1)).map f).prod •
          leftSMul 𝒜 ℳ ((L.take k).map f).prod (ϑ (f L[k]))) := by
  induction L with
  | nil => simp [h.map_one]
  | cons i L ih =>
    have hprod (L : List κ) (hL : ∀ i ∈ L, f i ∈ 𝒜 (w i)) : (L.map f).prod ∈ 𝒜 (L.map w).sum :=
      SetLike.list_prod_map_mem_graded L w f hL
    have hfi := hf i List.mem_cons_self
    have hL := fun a ha ↦ hf a (List.mem_cons_of_mem i ha)
    rw [List.map_cons, List.prod_cons, h.map_mul_leftSMul hfi (hprod L hL), ih hL]
    refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    congr 1
    · simp [one_leftSMul]
    · rw [← leftSMulLinear_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := hprod (L.take k) fun a ha ↦ hL a (List.mem_of_mem_take ha)
      rw [map_smul, leftSMulLinear_apply, leftSMul_op_smul hℳ, ← mul_leftSMul hℳ _ hk, smul_smul,
        ← pow_add]
      simp [Nat.mul_add, Nat.mul_comm]

omit [IsScalarTower R Aᵐᵒᵖ M] [DirectSum.Decomposition ℳ] in
/-- The value of a Γ-derivation on a power of a variable: $\vartheta(x^{(i)})=\vartheta(x)x^{(i-1)}$
for $i\ge1$, and $i=1$ if `x` has odd degree. -/
theorem map_variablePower (h : G.IsGammaDerivation ℳ e ϑ) (j : G.Variable) {k : ℕ} (hk : k ≠ 0)
    (hodd : Odd (G.varDegree j) → k ≤ 1) : ϑ (G.variablePower j k) =
      MulOpposite.op (G.variablePower j (k - 1)) • ϑ (G.generator j) := by
  rcases Nat.even_or_odd (G.varDegree j) with he | ho
  · rw [G.variablePower_of_even he, G.variablePower_of_even he, h.map_dpow_generator j he hk]
  · obtain rfl : k = 1 := le_antisymm (hodd ho) (Nat.one_le_iff_ne_zero.2 hk)
    rw [variablePower_one, Nat.sub_self, variablePower_zero, MulOpposite.op_one, one_smul]

/-- **Remark 6.2.2** [Avr98], the formula. The value of a Γ-derivation `ϑ` of homological degree `e`
on a normal Γ-monomial $x_1^{(i_1)}\cdots x_q^{(i_q)}$, $x_1<\cdots<x_q$.

Source statement: "It is easy to see by induction that […]
$\vartheta\bigl(x_{\lambda_1}^{(i_{\lambda_1})}\cdots x_{\lambda_q}^{(i_{\lambda_q})}\bigr)
=\sum_{j=1}^q(-1)^{s_{j-1}}x_{\lambda_1}^{(i_{\lambda_1})}\cdots
\vartheta\bigl(x_{\lambda_j}^{(i_{\lambda_j})}\bigr)\cdots x_{\lambda_q}^{(i_{\lambda_q})}$ where
$s_j=|\vartheta|\bigl(i_{\lambda_1}|x_{\lambda_1}|+\cdots+i_{\lambda_j}|x_{\lambda_j}|\bigr)$."

The monomial is `G.monomial ν` for the exponents `ν`, at most one on the variables of odd degree,
and the list of the $x_{\lambda_j}$ is `ν.support.sort`; the product of the factors before the
`k`-th acts on the left by `leftSMul`, and that of the factors after it on the right. The first
formula of the print, $\vartheta(x^{(i)})=\vartheta(x)x^{(i-1)}$, is `map_variablePower`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.2" "(the formula), coefficients in degree 0, variables in positive degree"]
theorem map_monomial [LinearOrder G.Variable]
    (hℳ : ∀ (p : ℤ) (i : ℕ) (v : M) (a : A), v ∈ ℳ p → a ∈ 𝒜 i →
      MulOpposite.op a • v ∈ ℳ (p - i)) (h : G.IsGammaDerivation ℳ e ϑ) (ν : G.Variable →₀ ℕ)
    (hν : ∀ j, Odd (G.varDegree j) → ν j ≤ 1) :
    ϑ (G.monomial ν) = ∑ k : Fin ν.support.sort.length,
      (-1 : R) ^ (e.natAbs * ((ν.support.sort.take k).map fun j ↦ ν j * G.varDegree j).sum) •
        (MulOpposite.op ((ν.support.sort.drop (k + 1)).map fun j ↦ G.variablePower j (ν j)).prod •
          leftSMul 𝒜 ℳ ((ν.support.sort.take k).map fun j ↦ G.variablePower j (ν j)).prod
            (ϑ (G.variablePower ν.support.sort[k] (ν ν.support.sort[k])))) :=
  h.map_list_prod hℳ (w := fun j ↦ ν j * G.varDegree j) _
    fun j _ ↦ G.variablePower_mem_grade j (ν j) (hν j)

end GradedDividedPowerPolynomial.IsGammaDerivation

end DividedPowers.TateResolution
