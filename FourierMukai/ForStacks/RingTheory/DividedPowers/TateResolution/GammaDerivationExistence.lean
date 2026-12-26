/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.GammaDerivationCommutator
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.StandardBasisDerivative
public import FourierMukai.Tags.Attribute

/-!
# Existence of Γ-derivations with values in a graded module

For a graded divided power polynomial algebra $P\langle X\rangle$ and a graded module $U$ over
it, every family of homogeneous elements $u_x\in U$ of homological degrees
$|x|+e$, $x\in X$, is the family of values on the variables of a unique $P$-linear Γ-derivation
$P\langle X\rangle\to U$ of homological degree $e$ ([Avr98, Remark 6.2.2]).

The Γ-derivation is defined on the standard basis by the formula for its values at the normal
Γ-monomials and extended by `P`-linearity; the Leibniz rule is checked on products of normal
monomials.

## Main definitions

* `…GradedDividedPowerPolynomial.standardGammaDerivation`: the map defined on the standard basis.

## Main results

* `…isGammaDerivation_standardGammaDerivation`: it is a Γ-derivation.
* `…existsUnique_isGammaDerivation`: existence and uniqueness of the Γ-derivation with
  prescribed values on the variables.

## Implementation notes

The conventions for graded modules are those of the module docstring of `GammaDerivation`: `U`
is a module `M` over `Aᵐᵒᵖ` with submodules `ℳ`, and `v ⋆ a` is `MulOpposite.op a • v`.  In terms of
the right action the printed formula is $\sum_ju_j\cdot\partial_j$, with the maps $\partial_j$ of
`StandardBasisDerivative`; the formula in its printed form is
`…IsGammaDerivation.map_monomial`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Remark 6.2.2.

## Tags

divided powers, derivation, Tate resolution, graded module
-/

@[expose] public section

universe u v w t

namespace DividedPowers.TateResolution

@[inherit_doc MulOpposite.op]
local notation:73 v:73 " ⋆ " a:74 => MulOpposite.op a • v

namespace GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [Ring P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}

section StandardBasis

variable (G : GradedDividedPowerPolynomial 𝒜 γ ι) [LinearOrder G.Variable] {M : Type t}
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]

/-- **The Γ-derivation with prescribed values on the variables, defined on the standard basis**: the
`P`-linear map with $x_1^{(i_1)}\cdots x_q^{(i_q)}\mapsto\sum_j(-1)^{s_{j-1}}x_1^{(i_1)}\cdots
u_jx_j^{(i_j-1)}\cdots x_q^{(i_q)}$, that is $\sum_ju_j\cdot\partial_j$. -/
noncomputable def standardGammaDerivation (u : G.Variable → M) : A →ₗ[R] M :=
  Finsupp.lsum R (fun j ↦ (LinearMap.toSpanSingleton Aᵐᵒᵖ M (u j)).restrictScalars R ∘ₗ
    (MulOpposite.opLinearEquiv R).toLinearMap) ∘ₗ G.partialDerivative

/-- The value of `G.standardGammaDerivation u` is $\sum_ju_j\cdot\partial_j(a)$, over any finite set
of variables containing those with $\partial_j(a)\ne0$. -/
theorem standardGammaDerivation_eq_sum (u : G.Variable → M) {a : A} {S : Finset G.Variable}
    (hS : (G.partialDerivative a).support ⊆ S) :
    G.standardGammaDerivation u a = ∑ j ∈ S, u j ⋆ G.partialDerivative a j :=
  Finsupp.sum_of_support_subset _ hS _ fun j _ ↦ by
    rw [map_zero]

/-- The value of `G.standardGammaDerivation u` at a power of a variable is
$u_j\cdot x_j^{(k-1)}$. -/
theorem standardGammaDerivation_variablePower (u : G.Variable → M) (j : G.Variable) {k : ℕ}
    (hk : Odd (G.varDegree j) → k ≤ 1) :
    G.standardGammaDerivation u (G.variablePower j k) = u j ⋆ G.variablePowerPred j k := by
  rw [G.standardGammaDerivation_eq_sum u (S := {j}) (by
    rw [partialDerivative_variablePower j hk]
    exact Finsupp.support_single_subset), Finset.sum_singleton,
    partialDerivative_variablePower j hk, Finsupp.single_eq_same]

/-- The value of `G.standardGammaDerivation u` at the variable `x_j` is `u j`. -/
theorem standardGammaDerivation_generator (u : G.Variable → M) (j : G.Variable) :
    G.standardGammaDerivation u (G.generator j) = u j := by
  rw [← variablePower_one, G.standardGammaDerivation_variablePower u j fun _ ↦ le_rfl,
    variablePowerPred_succ, variablePower_zero, MulOpposite.op_one, one_smul]

/-- The Leibniz rule for the derivative in one variable, acting on an element of `M`. -/
private theorem op_partialDerivative_mul_smul {m n : ℕ} {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 n)
    (j : G.Variable) (v : M) :
    v ⋆ G.partialDerivative (x * y) j = (v ⋆ G.partialDerivative x j) ⋆ y +
      (-1 : R) ^ (m * n) • ((v ⋆ G.partialDerivative y j) ⋆ x) := by
  rw [partialDerivative_mul hx y, MulOpposite.op_add, add_smul, MulOpposite.op_mul, mul_smul]
  congr 1
  rcases eq_zero_or_exists_of_mem_cohomologicalGrade 𝒜 (partialDerivative_mem hy j) with
    h | ⟨i, hi, h⟩
  · simp [h]
  · obtain rfl : n = i + G.varDegree j := by lia
    rw [IsStrictlyGradedComm.graded_comm hx h, smul_smul, ← pow_add, ← Nat.mul_add,
      Nat.add_comm, MulOpposite.op_smul, smul_assoc, MulOpposite.op_mul, mul_smul]

variable {G} {ℳ : ℤ → Submodule R M} {e : ℤ} {u : G.Variable → M}

/-- The map defined on the standard basis by the formula is a Γ-derivation. -/
theorem isGammaDerivation_standardGammaDerivation
    (hℳ : ∀ (p : ℤ) (i : ℕ) (v : M) (a : A), v ∈ ℳ p → a ∈ 𝒜 i → MulOpposite.op a • v ∈ ℳ (p - i))
    (hu : ∀ j, u j ∈ ℳ (-(G.varDegree j : ℤ) - e)) :
    G.IsGammaDerivation ℳ e (G.standardGammaDerivation u) where
  map_coefficient p := by
    rw [standardGammaDerivation, LinearMap.comp_apply, partialDerivative_coefficient, map_zero]
  map_mem {m x} hx := by
    rw [G.standardGammaDerivation_eq_sum u subset_rfl]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rcases eq_zero_or_exists_of_mem_cohomologicalGrade 𝒜 (partialDerivative_mem hx j) with
      h | ⟨n, hn, h⟩
    · rw [h, MulOpposite.op_zero, zero_smul]
      exact zero_mem _
    · rw [show -(m : ℤ) - e = -(G.varDegree j : ℤ) - e - n by lia]
      exact hℳ _ _ _ _ (hu j) h
  map_mul {m n x y} hx hy := by
    classical
    let S := (G.partialDerivative (x * y)).support ∪
      ((G.partialDerivative x).support ∪ (G.partialDerivative y).support)
    rw [G.standardGammaDerivation_eq_sum u (S := S) Finset.subset_union_left,
      G.standardGammaDerivation_eq_sum u (S := S)
        (Finset.subset_union_left.trans Finset.subset_union_right),
      G.standardGammaDerivation_eq_sum u (S := S)
        (Finset.subset_union_right.trans Finset.subset_union_right),
      Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact G.op_partialDerivative_mul_smul hx hy j (u j)
  map_dpow_generator j hj k hk := by
    rw [← G.variablePower_of_even hj, G.standardGammaDerivation_variablePower u j
      fun h ↦ absurd hj (Nat.not_even_iff_odd.2 h), G.variablePowerPred_of_even hj,
      standardGammaDerivation_generator, γ.dpowPred_of_ne_zero hk]

end StandardBasis

/-- **Remark 6.2.2** [Avr98], existence and uniqueness of Γ-derivations. For a graded divided power
polynomial algebra `A = P⟨X⟩`, a graded right module `M` over it with the pieces `ℳ`, an integer `e`
and elements $u_x\in M$ of homological degree $|x|+e$ for $x\in X$, there is a unique `P`-linear
Γ-derivation $\vartheta\colon P\langle X\rangle\to M$ of homological degree `e` with
$\vartheta(x)=u_x$ for all $x\in X$.

Source statement: "In particular, $\vartheta$ is determined by its value on $X$. Conversely, each
homogeneous map $X\to U$ extends to a (necessarily unique) $A$–linear Γ-derivation $\vartheta\colon
A\langle X\rangle\to U$."

The conventions (right modules, cohomological degrees, a Γ-derivation of homological degree `-n`
having cohomological degree `n`) are those of the module docstring of `GammaDerivation`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.2"
  "(existence and uniqueness), coefficients in degree 0, variables in positive degree"]
theorem existsUnique_isGammaDerivation (G : GradedDividedPowerPolynomial 𝒜 γ ι)
    {M : Type t} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
    (ℳ : ℤ → Submodule R M)
    (hℳ : ∀ (p : ℤ) (i : ℕ) (v : M) (a : A), v ∈ ℳ p → a ∈ 𝒜 i → MulOpposite.op a • v ∈ ℳ (p - i))
    (e : ℤ) (u : G.Variable → M) (hu : ∀ j, u j ∈ ℳ (-(G.varDegree j : ℤ) - e)) :
    ∃! ϑ : A →ₗ[R] M, G.IsGammaDerivation ℳ e ϑ ∧ ∀ j, ϑ (G.generator j) = u j := by
  classical
  let _ : LinearOrder G.Variable := linearOrderOfSTO WellOrderingRel
  exact ⟨G.standardGammaDerivation u, ⟨G.isGammaDerivation_standardGammaDerivation hℳ hu,
    G.standardGammaDerivation_generator u⟩, fun ψ hψ ↦ hψ.1.ext_of_generator
      (G.isGammaDerivation_standardGammaDerivation hℳ hu) fun j ↦ by
        rw [hψ.2 j, standardGammaDerivation_generator]⟩

end GradedDividedPowerPolynomial

end DividedPowers.TateResolution
