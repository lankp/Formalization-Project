/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/GradedDerivation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.Homology.GradedAlgebra

/-!
# Graded derivations of degree $-1$

A graded derivation satisfies the axioms of a differential graded algebra except $d^2 = 0$.

## Main definitions

* `DividedPowers.TateResolution.IsGradedDerivation`: a linear map is a graded derivation of degree
  $-1$.

## References

* [Stacks Project, Tag 09PK](https://stacks.math.columbia.edu/tag/09PK)
* [Stacks Project, Tag 09PS](https://stacks.math.columbia.edu/tag/09PS)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- A linear map $d$ is a graded derivation of degree $-1$: it lowers degrees by one and
$d(xy) = d(x)y + (-1)^i x\,d(y)$ for $x$ of degree $i$. -/
class IsGradedDerivation (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (d : A →ₗ[R] A) : Prop where
  /-- The derivation is zero in degree zero. -/
  d_grade_zero : ∀ {x : A}, x ∈ 𝒜 0 → d x = 0
  /-- The derivation lowers degrees by one. -/
  d_mem : ∀ {n : ℕ} {x : A}, x ∈ 𝒜 (n + 1) → d x ∈ 𝒜 n
  /-- The Leibniz rule with signs. -/
  leibniz : ∀ {i j : ℕ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j →
    d (x * y) = d x * y + (-1 : R) ^ i • (x * d y)

/-- The differential of a differential graded algebra is a graded derivation. -/
instance IsDifferentialGradedAlgebra.toIsGradedDerivation (𝒜 : ℕ → Submodule R A)
    [GradedAlgebra 𝒜] (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d] :
    IsGradedDerivation 𝒜 d where
  d_grade_zero := IsDifferentialGradedAlgebra.d_grade_zero
  d_mem := IsDifferentialGradedAlgebra.d_mem
  leibniz := IsDifferentialGradedAlgebra.leibniz

/-- A graded derivation with $d^2 = 0$ is a differential. -/
theorem IsGradedDerivation.of_d_sq_zero (𝒜 : ℕ → Submodule R A)
    [GradedAlgebra 𝒜] (d : A →ₗ[R] A) [IsGradedDerivation 𝒜 d]
    (hsq : ∀ x : A, d (d x) = 0) : IsDifferentialGradedAlgebra 𝒜 d where
  d_grade_zero := IsGradedDerivation.d_grade_zero
  d_mem := IsGradedDerivation.d_mem
  d_sq_zero := hsq
  leibniz := IsGradedDerivation.leibniz

/-- Let $d(T_j) = v_j$ for elements $T_j$ of degree $n + 1$. Then every combination of the $v_j$
with coefficients of degree $0$ is the image of an element of degree $n + 1$. -/
@[stacks 09PN "a spanning family kills every cycle of its degree, degree-zero coefficients"]
theorem exists_boundary_of_gradeZero_combination (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    (d : A →ₗ[R] A) [IsGradedDerivation Aᵢ d] {J : Type*} (v T : J → A) (n : ℕ)
    (hT : ∀ j : J, T j ∈ Aᵢ (n + 1)) (hdT : ∀ j : J, d (T j) = v j)
    (s : Finset J) (c : J → A) (hc : ∀ j : J, c j ∈ Aᵢ 0) :
    ∃ b : A, b ∈ Aᵢ (n + 1) ∧ d b = ∑ j ∈ s, c j * v j := by
  refine ⟨∑ j ∈ s, c j * T j, Submodule.sum_mem _ fun j _ ↦ ?_, ?_⟩
  · simpa using SetLike.GradedMul.mul_mem (hc j) (hT j)
  · rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [IsGradedDerivation.leibniz (𝒜 := Aᵢ) (d := d) (hc j) (hT j),
        IsGradedDerivation.d_grade_zero (𝒜 := Aᵢ) (d := d) (hc j), hdT j]
      simp

end DividedPowers.TateResolution
