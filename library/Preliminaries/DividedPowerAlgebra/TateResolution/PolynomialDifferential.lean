/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/PolynomialDifferential.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the correspondence of derivations
and homomorphisms in its own module.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomialMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Derivation

/-!
# Derivations of an algebra of divided power polynomials

Let $A$ be an algebra of divided power polynomials over $P$. The values of a graded derivation of
$A$ over $P$ that is compatible with the divided powers can be chosen freely at the variables.

## Main results

* `DividedPowers.TateResolution.exists_differential_gradedDividedPowerPolynomial`: the derivation
  with given values at the variables.

## References

* [Stacks Project, Tag 09PM](https://stacks.math.columbia.edu/tag/09PM)
* [Stacks Project, Tag 09PS](https://stacks.math.columbia.edu/tag/09PS)
-/

public section

namespace DividedPowers.TateResolution

universe u v w

open OddVariableExtension

variable {R : Type u} {P : Type v} {A : Type w}
  [CommRing R] [Ring P] [Algebra R P] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  (γ : DividedPowerStructure 𝒜) (ι : P →ₐ[R] A)

/-- Let $A$ be an algebra of divided power polynomials over $P$ in the variables $T_j$ of degree
$n_j + 1$ and $t_j \in A_{n_j}$. There is a graded derivation $D$ of $A$ that is compatible with the
divided powers, vanishes on $P$ and has $D(T_j) = t_j$. -/
theorem exists_differential_gradedDividedPowerPolynomial
    (h : GradedDividedPowerPolynomial 𝒜 γ ι)
    (t : (Σ n : ℕ, h.indices n) → A) (ht : ∀ j, t j ∈ 𝒜 j.1) :
    ∃ D : A →ₗ[R] A,
      (∀ p : P, D (ι p) = 0) ∧
      (∀ j : Σ n : ℕ, h.indices n, D (h.generator j) = t j) ∧
      (∀ x : A, x ∈ 𝒜 0 → D x = 0) ∧
      (∀ (n : ℕ) (x : A), x ∈ 𝒜 (n + 1) → D x ∈ 𝒜 n) ∧
      (∀ (i j : ℕ) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
        D (x * y) = D x * y + (-1 : R) ^ i • (x * D y)) ∧
      (∀ (n : ℕ) (x : A), n ≠ 0 → x ∈ positiveEvenPart 𝒜 →
        D (γ.dpow n x) = D x * γ.dpow (n - 1) x) := by
  let s (j : Σ n : ℕ, h.indices n) : OddVariableExtension 𝒜 1 :=
    (coefficients 𝒜 1).symm (h.generator j, signRingHom 𝒜 1 (t j))
  obtain ⟨g, ⟨hgι, hgT, hggr, hgdp⟩, -⟩ := existsUnique_gradedDividedPowerPolynomial_map 𝒜 γ ι h
    (grade 𝒜 1) (oddVariableDividedPowerStructure 𝒜 γ 1 one_pos odd_one)
    ((inclusionAlgHom 𝒜 1).comp ι) (fun p ↦ inclusion_mem_grade 𝒜 1 0 (h.coefficient_mem p)) s
    fun j ↦ (mem_grade_succ_iff_coefficients 𝒜 j.1 _).2
      ⟨h.generator_mem j, signRingHom_mem 𝒜 1 _ (ht j)⟩
  have hfst : (fstAlgHom 𝒜).comp g = AlgHom.id R A :=
    (existsUnique_gradedDividedPowerPolynomial_map 𝒜 γ ι h 𝒜 γ ι h.coefficient_mem h.generator
      h.generator_mem).unique
      ⟨fun p ↦ congrArg (fstAlgHom 𝒜) (hgι p), fun j ↦ congrArg (fstAlgHom 𝒜) (hgT j),
        fun m a ha ↦ fstAlgHom_mem 𝒜 m _ (hggr m a ha), fun n a ha ↦
          (congrArg (fstAlgHom 𝒜) (hgdp n a ha)).trans
            (fstAlgHom_dpow 𝒜 γ n _ (ringHom_mem_positiveEvenPart 𝒜 _ g hggr ha)).symm⟩
      ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ha ↦ ha, fun _ _ _ ↦ rfl⟩
  obtain ⟨D, hD, hDγ, hDg⟩ :=
    exists_derivation_of_algHom γ g hggr (fun n a ha ↦ (hgdp n a ha).symm) hfst
  refine ⟨D, fun p ↦ ?_, fun j ↦ ?_, fun x hx ↦ hD.d_grade_zero hx, fun n x hx ↦ hD.d_mem hx,
    fun i j x y hx hy ↦ hD.leibniz hx hy, fun n x hn hx ↦ hDγ.d_dpow hn hx⟩
  · rw [hDg, hgι]
    exact map_zero _
  · rw [hDg, hgT, LinearEquiv.apply_symm_apply]
    exact signRingHom_involutive 𝒜 1 (t j)

end DividedPowers.TateResolution
