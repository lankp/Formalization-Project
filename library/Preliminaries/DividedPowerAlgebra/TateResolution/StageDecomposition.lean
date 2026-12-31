/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/StageDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import all Preliminaries.DividedPowerAlgebra.TateResolution.GradedBasis
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedBasis

/-!
# The expansion along one variable

Let $S$ be a finite set of variables of a graded divided power polynomial algebra, $T_j$ another
variable, and $U = S \cup \{j\}$. The elements of the stage of $U$ are the polynomials in $T_j$ with
coefficients in the stage of $S$, in a unique way.

## Main results

* `DividedPowers.TateResolution.stage_insert_odd_decomposition`,
  `stage_insert_even_decomposition`: the expansion for $T_j$ of odd and of even degree.

## References

* [Stacks Project, Tag 09PS](https://stacks.math.columbia.edu/tag/09PS)
* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

variable {R : Type u} {P : Type v} {A : Type w}
  [CommRing R] [Ring P] [Algebra R P] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}

/-- If $T_j$ has odd degree, then every element of the stage of $U$ is $b_0 + b_1 T_j$ with $b_0,
b_1$ in the stage of $S$, in a unique way. -/
theorem stage_insert_odd_decomposition
    (hp : GradedDividedPowerPolynomial 𝒜 γ ι)
    (S U : Finset (Σ n : ℕ, hp.indices n)) (j : Σ n : ℕ, hp.indices n) (hj : j ∉ S)
    (hU : ∀ k, k ∈ U ↔ k = j ∨ k ∈ S) (hodd : Odd (j.1 + 1)) :
    (∀ b ∈ finiteVariableStage γ ι hp.generator U,
        ∃ b₀ b₁ : A, b₀ ∈ finiteVariableStage γ ι hp.generator S ∧
          b₁ ∈ finiteVariableStage γ ι hp.generator S ∧
          b = b₀ + b₁ * hp.generator j) ∧
      (∀ b₀ b₁ : A, b₀ ∈ finiteVariableStage γ ι hp.generator S →
        b₁ ∈ finiteVariableStage γ ι hp.generator S →
        b₀ + b₁ * hp.generator j = 0 → b₀ = 0 ∧ b₁ = 0) := by
  refine ⟨fun b hb ↦ ?_, (hp.odd_decomposition hj hodd hU).2⟩
  let := Classical.decEq hp.Variable
  obtain rfl : U = insert j S := Finset.ext fun a ↦ (hU a).trans Finset.mem_insert.symm
  obtain ⟨_, -, Sᵢ, _, _, _, -, h, -⟩ := hp.successor S j hj
  obtain ⟨e, he, ht, -⟩ := h hodd
  obtain ⟨x, hx⟩ := e.surjective ⟨b, hb⟩
  exact ⟨_, _, SetLike.coe_mem _, SetLike.coe_mem _, (congrArg Subtype.val hx).symm.trans
    (GradedDividedPowerPolynomial.coe_oddEquiv he ht x)⟩

/-- If $T_j$ has even degree, then every element of the stage of $U$ is $\sum_n a_n T_j^{(n)}$ with
$a_n$ in the stage of $S$, in a unique way. -/
theorem stage_insert_even_decomposition
    (hp : GradedDividedPowerPolynomial 𝒜 γ ι)
    (S U : Finset (Σ n : ℕ, hp.indices n)) (j : Σ n : ℕ, hp.indices n) (hj : j ∉ S)
    (hU : ∀ k, k ∈ U ↔ k = j ∨ k ∈ S) (heven : Even (j.1 + 1)) :
    (∀ b ∈ finiteVariableStage γ ι hp.generator U,
        ∃ (s : Finset ℕ) (a : ℕ → A),
          (∀ n, a n ∈ finiteVariableStage γ ι hp.generator S) ∧
          b = ∑ n ∈ s, a n * γ.dpow n (hp.generator j)) ∧
      (∀ (s : Finset ℕ) (a : ℕ → A),
        (∀ n, a n ∈ finiteVariableStage γ ι hp.generator S) →
        ∑ n ∈ s, a n * γ.dpow n (hp.generator j) = 0 → ∀ n ∈ s, a n = 0) := by
  have hc (n : ℕ) (a : A) : a * γ.dpow n (hp.generator j) = hp.variablePower j n * a := by
    rw [hp.variablePower_of_even heven, evenPart_mul_comm 𝒜
      (dpow_mem_evenPart 𝒜 γ n (hp.generator_mem_positiveEvenPart heven))]
  simp only [hc]
  refine ⟨fun b hb ↦ ?_, (hp.even_decomposition hj heven hU).2⟩
  let := Classical.decEq hp.Variable
  obtain rfl : U = insert j S := Finset.ext fun a ↦ (hU a).trans Finset.mem_insert.symm
  obtain ⟨_, -, Sᵢ, _, _, δ, -, -, h⟩ := hp.successor S j hj
  have : Fact (Even (j.1 + 1)) := ⟨heven⟩
  obtain ⟨e, he, ht, -, hdp⟩ := h heven
  obtain ⟨x, hx⟩ := e.surjective ⟨b, hb⟩
  exact ⟨_, fun n ↦ x.coeff n, fun n ↦ SetLike.coe_mem _, (congrArg Subtype.val hx).symm.trans
    (GradedDividedPowerPolynomial.coe_evenEquiv he (fun k ↦
      (GradedDividedPowerPolynomial.coe_monomial_of_evenEquiv ht hdp k).trans
        (hp.variablePower_of_even heven k).symm) x)⟩

end DividedPowers.TateResolution
