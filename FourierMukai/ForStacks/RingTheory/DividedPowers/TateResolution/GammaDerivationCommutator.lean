/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.DividedPowerPred
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.GammaDerivation
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.GradingSign
public import Mathlib.Tactic.Module
public import StacksFrontier.Algebra.DifferentialGraded.Sign

/-!
# The commutator of a Γ-derivation with the differentials

Let $P\langle X\rangle$ be a graded divided power polynomial algebra with a differential `d`, and
`M` a graded right module over it with a map `δ` of degree one satisfying the Leibniz rule
$\delta(v\cdot a)=\delta(v)\cdot a+(-1)^{|v|}v\cdot d(a)$.  If `ϑ` is a Γ-derivation with values
in `M`, then so is $\delta\vartheta-(-1)^{|\vartheta|}\vartheta d$ ([Avr98, Remark 6.2.2]).  The map
`δ` is not required to have square zero, so that the statement applies to the module of
Γ-differentials before its differential is known to be one ([Avr98, proof of Proposition 6.2.3]).

## Main results

* `…IsGammaDerivation.comp_sub_smul_comp`: the commutator of a Γ-derivation with the
  differentials is a Γ-derivation.

## Implementation notes

The conventions are those of the module docstring of `GammaDerivation`: a Γ-derivation of
homological degree `-n` has cohomological degree `n`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Remark 6.2.2.

## Tags

divided powers, derivation, differential, Leibniz rule
-/

@[expose] public section

universe u v w

namespace DividedPowers.TateResolution

@[inherit_doc MulOpposite.op]
local notation:73 v:73 " ⋆ " a:74 => MulOpposite.op a • v

section Graded

variable {R : Type u} {A : Type w} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

omit [GradedAlgebra 𝒜] in
/-- An element of the piece of cohomological degree `q` is zero or homogeneous of homological
degree `m` with `q = -m`. -/
theorem eq_zero_or_exists_of_mem_cohomologicalGrade {q : ℤ} {a : A}
    (ha : a ∈ cohomologicalGrade 𝒜 q) : a = 0 ∨ ∃ m : ℕ, q = -(m : ℤ) ∧ a ∈ 𝒜 m := by
  by_cases hq : q ≤ 0
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hq
    exact Or.inr ⟨m, rfl, by rwa [cohomologicalGrade_neg_natCast] at ha⟩
  · exact Or.inl (eq_zero_of_mem_cohomologicalGrade_of_pos 𝒜 (by lia) ha)

variable (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d]

/-- The differential of a divided power: $\partial(x^{(n)})=\partial(x)\,x^{(n-1)}$, zero for
$n=0$. -/
theorem differential_dpow [IsStrictlyGradedComm 𝒜] (γ : DividedPowerStructure 𝒜)
    [IsCompatibleWithDifferential γ d] (n : ℕ) {x : A} (hx : x ∈ positiveEvenPart 𝒜) :
    d (γ.dpow n x) = d x * γ.dpowPred n x := by
  cases n with
  | zero =>
    rw [γ.dpow_zero hx, DividedPowerStructure.dpowPred_zero, mul_zero]
    exact IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (SetLike.one_mem_graded 𝒜)
  | succ n => exact IsCompatibleWithDifferential.d_dpow (Nat.succ_ne_zero n) hx

end Graded

namespace GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [Ring P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}

/-! ### Γ-derivations -/

/-- The zero map is a Γ-derivation of every degree. -/
theorem isGammaDerivation_zero (G : GradedDividedPowerPolynomial 𝒜 γ ι) {M : Type w}
    [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] (ℳ : ℤ → Submodule R M) (e : ℤ) :
    G.IsGammaDerivation ℳ e (0 : A →ₗ[R] M) where
  map_coefficient _ := rfl
  map_mem _ := zero_mem _
  map_mul _ _ := by simp
  map_dpow_generator _ _ _ _ := by simp

namespace IsGammaDerivation

variable {G : GradedDividedPowerPolynomial 𝒜 γ ι} {M : Type w} [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] {ℳ : ℤ → Submodule R M} {e : ℤ} {ϑ : A →ₗ[R] M}

/-- A Γ-derivation vanishes at one. -/
protected theorem map_one (h : G.IsGammaDerivation ℳ e ϑ) : ϑ 1 = 0 := by
  rw [← map_one ι, h.map_coefficient]

/-- A Γ-derivation `ϑ` satisfies $\vartheta(x^{(n)})=\vartheta(x)\cdot x^{(n-1)}$ on the
variables of even degree, both sides being zero for $n=0$. -/
theorem map_dpow_generator_dpowPred (h : G.IsGammaDerivation ℳ e ϑ) (j : G.Variable)
    (hj : Even (G.varDegree j)) (n : ℕ) :
    ϑ (γ.dpow n (G.generator j)) = ϑ (G.generator j) ⋆ γ.dpowPred n (G.generator j) := by
  cases n with
  | zero =>
    rw [γ.dpow_zero (G.generator_mem_positiveEvenPart hj), h.map_one,
      DividedPowerStructure.dpowPred_zero, MulOpposite.op_zero, zero_smul]
  | succ n => exact h.map_dpow_generator j hj (Nat.succ_ne_zero n)

/-- A Γ-derivation of homological degree `e` lowers cohomological degrees by `e`. -/
theorem map_mem_cohomologicalGrade (h : G.IsGammaDerivation ℳ e ϑ) {q : ℤ} {a : A}
    (ha : a ∈ cohomologicalGrade 𝒜 q) : ϑ a ∈ ℳ (q - e) := by
  rcases eq_zero_or_exists_of_mem_cohomologicalGrade 𝒜 ha with rfl | ⟨m, rfl, hm⟩
  · rw [map_zero]
    exact zero_mem _
  · exact h.map_mem hm

private theorem gradedSign_neg_sub_neg (n : ℤ) (m : ℕ) :
    DifferentialGraded.gradedSign R (-(m : ℤ) - -n) =
      DifferentialGraded.gradedSign R n * (-1) ^ m := by
  rw [sub_neg_eq_add, DifferentialGraded.gradedSign_add, DifferentialGraded.gradedSign,
    Int.natAbs_neg, Int.natAbs_natCast, mul_comm]

/-- The Leibniz rule of a Γ-derivation at `d(x)y`. -/
private theorem map_differential_mul {d : A →ₗ[R] A} [IsDifferentialGradedAlgebra 𝒜 d]
    (h : G.IsGammaDerivation ℳ e ϑ) {i j : ℕ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    ϑ (d x * y) = ϑ (d x) ⋆ y + (-1 : R) ^ (i * j + j) • (ϑ y ⋆ d x) := by
  cases i with
  | zero => simp [IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := d) hx]
  | succ i =>
    rw [h.map_mul (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (d := d) hx) hy]
    congr 2
    exact neg_one_pow_congr (by simp only [Nat.even_add, Nat.even_mul, Nat.not_even_one]; tauto)

/-- The Leibniz rule of a Γ-derivation at `x d(y)`. -/
private theorem map_mul_differential {d : A →ₗ[R] A} [IsDifferentialGradedAlgebra 𝒜 d]
    (h : G.IsGammaDerivation ℳ e ϑ) {i j : ℕ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    ϑ (x * d y) = ϑ x ⋆ d y + (-1 : R) ^ (i * j + i) • (ϑ (d y) ⋆ x) := by
  cases j with
  | zero => simp [IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := d) hy]
  | succ j =>
    rw [h.map_mul hx (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (d := d) hy)]
    congr 2
    exact neg_one_pow_congr (by simp only [Nat.even_add, Nat.even_mul, Nat.not_even_one]; tauto)

/-- The Leibniz rule for the commutator of a Γ-derivation with the differentials. -/
private theorem comp_sub_smul_comp_apply_mul [IsScalarTower R Aᵐᵒᵖ M] {d : A →ₗ[R] A}
    [IsDifferentialGradedAlgebra 𝒜 d] {δ : M →ₗ[R] M}
    (hδd : ∀ {p : ℤ} {v : M} {i : ℕ} {a : A}, v ∈ ℳ p → a ∈ 𝒜 i →
      δ (v ⋆ a) = δ v ⋆ a + DifferentialGraded.gradedSign R p • (v ⋆ d a))
    {n : ℤ} (h : G.IsGammaDerivation ℳ (-n) ϑ) {i j : ℕ} {x y : A} (hx : x ∈ 𝒜 i)
    (hy : y ∈ 𝒜 j) :
    (δ ∘ₗ ϑ - DifferentialGraded.gradedSign R n • (ϑ ∘ₗ d)) (x * y) =
      (δ ∘ₗ ϑ - DifferentialGraded.gradedSign R n • (ϑ ∘ₗ d)) x ⋆ y + (-1 : R) ^ (i * j) •
        ((δ ∘ₗ ϑ - DifferentialGraded.gradedSign R n • (ϑ ∘ₗ d)) y ⋆ x) := by
  have h3 : (-1 : R) ^ i * (-1) ^ i = 1 := by
    rw [← pow_add, ← two_mul, (even_two_mul i).neg_one_pow]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  rw [h.map_mul hx hy, map_add, δ.map_smul, hδd (h.map_mem hx) hy, hδd (h.map_mem hy) hx,
    gradedSign_neg_sub_neg, gradedSign_neg_sub_neg,
    IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) hx hy, map_add, ϑ.map_smul,
    h.map_differential_mul hx hy, h.map_mul_differential hx hy,
    pow_add, pow_add, smul_sub, smul_sub, smul_comm (MulOpposite.op y) (_ : R) (ϑ (d x)),
    smul_comm (MulOpposite.op x) (_ : R) (ϑ (d y))]
  generalize δ (ϑ x) ⋆ y = v₁, δ (ϑ y) ⋆ x = v₂, ϑ (d x) ⋆ y = v₃, ϑ (d y) ⋆ x = v₄,
    ϑ x ⋆ d y = v₅, ϑ y ⋆ d x = v₆
  linear_combination (norm := module)
    (-(DifferentialGraded.gradedSign R n * (-1) ^ (i * j)) * h3) • v₄

/-- **The commutator of a Γ-derivation with the differentials is a Γ-derivation**
([Avr98, Remark 6.2.2]).  Let `δ` be a map of cohomological degree one on the graded right module
`M` with $\delta(v\cdot a)=\delta(v)\cdot a+(-1)^{|v|}v\cdot d(a)$ for homogeneous `v` and `a`.  If
`ϑ` is a Γ-derivation of cohomological degree `n` with values in `M`, then
$\delta\vartheta-(-1)^n\vartheta d$ is one of cohomological degree `n + 1`. -/
theorem comp_sub_smul_comp [IsScalarTower R Aᵐᵒᵖ M] {d : A →ₗ[R] A}
    [IsDifferentialGradedAlgebra 𝒜 d] [IsCompatibleWithDifferential γ d] {δ : M →ₗ[R] M}
    (hδ : ∀ {p : ℤ} {v : M}, v ∈ ℳ p → δ v ∈ ℳ (p + 1))
    (hδd : ∀ {p : ℤ} {v : M} {i : ℕ} {a : A}, v ∈ ℳ p → a ∈ 𝒜 i →
      δ (v ⋆ a) = δ v ⋆ a + DifferentialGraded.gradedSign R p • (v ⋆ d a))
    {n : ℤ} (h : G.IsGammaDerivation ℳ (-n) ϑ) :
    G.IsGammaDerivation ℳ (-(n + 1))
      (δ ∘ₗ ϑ - DifferentialGraded.gradedSign R n • (ϑ ∘ₗ d)) where
  map_coefficient p := by
    simp [h.map_coefficient,
      IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := d) (G.coefficient_mem p)]
  map_mem {m x} hx := by
    have hx' : x ∈ cohomologicalGrade 𝒜 (-(m : ℤ)) := by rwa [cohomologicalGrade_neg_natCast]
    have h1 := hδ (h.map_mem hx)
    have h2 := h.map_mem_cohomologicalGrade (d_mem_cohomologicalGrade 𝒜 d hx')
    rw [show -(m : ℤ) - -n + 1 = -m - -(n + 1) by ring] at h1
    rw [show -(m : ℤ) + 1 - -n = -m - -(n + 1) by ring] at h2
    exact sub_mem h1 (Submodule.smul_mem _ _ h2)
  map_mul hx hy := h.comp_sub_smul_comp_apply_mul hδd hx hy
  map_dpow_generator j hj k hk := by
    have hx := G.generator_mem_positiveEvenPart hj
    have hs : DifferentialGraded.gradedSign R (-(G.varDegree j : ℤ) - -n) =
        DifferentialGraded.gradedSign R n := by
      rw [gradedSign_neg_sub_neg, hj.neg_one_pow, mul_one]
    have h1 := h.map_mul_of_mem_right (d (G.generator j)) (G.dpow_generator_mem_grade hj (k - 1))
    rw [signRingHom_eq_self_of_even (hj.mul_left _), h.map_dpow_generator_dpowPred j hj,
      ← mul_smul, ← MulOpposite.op_mul,
      evenPart_mul_comm 𝒜 (γ.dpowPred_mem_evenPart (k - 1) hx)] at h1
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [h.map_dpow_generator j hj hk, IsCompatibleWithDifferential.d_dpow hk hx, h1,
      hδd (h.map_mem (G.generator_mem_grade j)) (G.dpow_generator_mem_grade hj (k - 1)), hs,
      differential_dpow 𝒜 d γ (k - 1) hx, smul_sub, smul_add, smul_comm (MulOpposite.op _) (_ : R)]
    abel

end IsGammaDerivation

end GradedDividedPowerPolynomial

end DividedPowers.TateResolution
