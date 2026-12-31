/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableDerivation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the lemmas on additive maps in a
module of their own; new proofs.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedDerivation

/-!
# Additive maps that satisfy the Leibniz rule

An additive map of a graded algebra over $R$ that vanishes in degree $0$ and satisfies the Leibniz
rule with signs on homogeneous elements is $R$-linear.

## Main definitions

* `DividedPowers.TateResolution.gradedDerivationToLinearMap`: the map as a linear map.

## References

* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The Leibniz rule for a homogeneous left factor and an arbitrary right factor. -/
theorem leibniz_of_mem_grade_left (D : A →+ A)
    (hleib : ∀ (i j : ℕ) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
      D (x * y) = D x * y + (-1 : R) ^ i • (x * D y))
    {i : ℕ} {x : A} (hx : x ∈ 𝒜 i) (y : A) :
    D (x * y) = D x * y + (-1 : R) ^ i • (x * D y) := by
  induction y using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous y => exact hleib i _ x y hx y.2
  | add y z hy hz =>
    rw [mul_add, map_add, hy, hz, map_add, mul_add, mul_add, smul_add]
    abel

/-- An additive map that vanishes in degree $0$ and satisfies the Leibniz rule with signs is
$R$-linear. -/
theorem map_smul_of_graded_leibniz (D : A →+ A)
    (hzero : ∀ x : A, x ∈ 𝒜 0 → D x = 0)
    (hleib : ∀ (i j : ℕ) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
      D (x * y) = D x * y + (-1 : R) ^ i • (x * D y))
    (r : R) (x : A) : D (r • x) = r • D x := by
  have hmem : algebraMap R A r ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 r
  rw [Algebra.smul_def, leibniz_of_mem_grade_left 𝒜 D hleib hmem x, hzero _ hmem, zero_mul,
    zero_add, pow_zero, one_smul, Algebra.smul_def]

/-- An additive map that vanishes in degree $0$ and satisfies the Leibniz rule with signs, as a
linear map. -/
noncomputable def gradedDerivationToLinearMap (D : A →+ A)
    (hzero : ∀ x : A, x ∈ 𝒜 0 → D x = 0)
    (hleib : ∀ (i j : ℕ) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
      D (x * y) = D x * y + (-1 : R) ^ i • (x * D y)) :
    A →ₗ[R] A where
  toFun := D
  map_add' := D.map_add
  map_smul' := map_smul_of_graded_leibniz 𝒜 D hzero hleib

/-- The linear map has the values of the additive map. -/
@[simp]
theorem gradedDerivationToLinearMap_apply (D : A →+ A)
    (hzero : ∀ x : A, x ∈ 𝒜 0 → D x = 0)
    (hleib : ∀ (i j : ℕ) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
      D (x * y) = D x * y + (-1 : R) ^ i • (x * D y)) (x : A) :
    gradedDerivationToLinearMap 𝒜 D hzero hleib x = D x := rfl

/-- If the additive map lowers degrees by one, then the linear map is a graded derivation. -/
theorem isGradedDerivation_toLinearMap (D : A →+ A)
    (hzero : ∀ x : A, x ∈ 𝒜 0 → D x = 0)
    (hmem : ∀ (n : ℕ) (x : A), x ∈ 𝒜 (n + 1) → D x ∈ 𝒜 n)
    (hleib : ∀ (i j : ℕ) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
      D (x * y) = D x * y + (-1 : R) ^ i • (x * D y)) :
    IsGradedDerivation 𝒜 (gradedDerivationToLinearMap 𝒜 D hzero hleib) where
  d_grade_zero hx := hzero _ hx
  d_mem hx := hmem _ _ hx
  leibniz hx hy := hleib _ _ _ _ hx hy

end DividedPowers.TateResolution
