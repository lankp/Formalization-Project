/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.GammaDerivationCommutator
public import StacksFrontier.Algebra.DifferentialGraded.Module.CochainComplex

/-!
# The module of Γ-derivations

For a graded divided power polynomial algebra $P\langle X\rangle$ and a graded right module `M` over
it, the Γ-derivations $P\langle X\rangle\to M$ of a fixed degree form a submodule of the linear
maps, and the left action of $P\langle X\rangle$ on the target, $(b\alpha)(b')=b\,\alpha(b')$, sends
Γ-derivations to Γ-derivations ([Avr98, Remark 6.2.2]).

## Main definitions

* `DividedPowers.TateResolution.leftSMulLinear`: the left action
  $b\cdot v=(-1)^{|b||v|}v\cdot b$ of an element of the algebra, as a linear map.
* `…GradedDividedPowerPolynomial.gammaDerivations`: the submodule of the Γ-derivations of a
  fixed degree.

## Main results

* `DividedPowers.TateResolution.leftSMul_op_smul`: the left and the right action commute.
* `…IsGammaDerivation.leftSMulLinear_comp`: the maps $b\vartheta$ are Γ-derivations.

## Implementation notes

The conventions are those of the module docstring of `GammaDerivation`.  For `b` of homological
degree `i` and `ϑ` of homological degree `e`, the Γ-derivation $b\vartheta$ has homological degree
`e + i`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Remark 6.2.2.

## Tags

divided powers, derivation, graded module
-/

@[expose] public section

universe u v w t

namespace DividedPowers.TateResolution

section LeftAction

variable {R : Type u} {A : Type w} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]
  {M : Type t} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]

variable (𝒜 ℳ) in
/-- The left action $b\cdot v=(-1)^{|b||v|}v\cdot b$ of an element `b` of a graded algebra on a
graded right module over it, as a linear map in `v`. -/
noncomputable def leftSMulLinear (b : A) : M →ₗ[R] M where
  toFun := leftSMul 𝒜 ℳ b
  map_add' := leftSMul_add 𝒜 ℳ b
  map_smul' r v := by
    induction v using DirectSum.Decomposition.inductionOn ℳ with
    | zero => rw [smul_zero, leftSMul_of_mem 𝒜 b (ℳ 0).zero_mem, smul_zero, smul_zero]
    | @homogeneous p v =>
      rw [leftSMul_of_mem 𝒜 b v.2, leftSMul_of_mem 𝒜 b ((ℳ p).smul_mem r v.2)]
      exact smul_comm _ r _
    | add v v' hv hv' => rw [smul_add, leftSMul_add, hv, hv', leftSMul_add, smul_add]

/-- The linear map `leftSMulLinear 𝒜 ℳ b` is the left action of `b`. -/
@[simp]
theorem leftSMulLinear_apply (b : A) (v : M) : leftSMulLinear 𝒜 ℳ b v = leftSMul 𝒜 ℳ b v :=
  rfl

/-- The left action of an element of homological degree `i` lowers cohomological degrees by
`i`. -/
theorem leftSMul_mem (hℳ : ∀ (p : ℤ) (i : ℕ) (v : M) (a : A), v ∈ ℳ p → a ∈ 𝒜 i →
    MulOpposite.op a • v ∈ ℳ (p - i)) {i : ℕ} {b : A} (hb : b ∈ 𝒜 i) {p : ℤ} {v : M}
    (hv : v ∈ ℳ p) : leftSMul 𝒜 ℳ b v ∈ ℳ (p - i) := by
  rw [leftSMul_of_mem_of_mem hb hv]
  exact Submodule.smul_mem _ _ (hℳ p i v b hv hb)

/-- The left and the right action of a graded commutative algebra on a graded module commute. -/
theorem leftSMul_op_smul [IsStrictlyGradedComm 𝒜]
    (hℳ : ∀ (p : ℤ) (i : ℕ) (v : M) (a : A), v ∈ ℳ p → a ∈ 𝒜 i →
      MulOpposite.op a • v ∈ ℳ (p - i)) (b a : A) (v : M) :
    leftSMul 𝒜 ℳ b (MulOpposite.op a • v) = MulOpposite.op a • leftSMul 𝒜 ℳ b v := by
  induction v using DirectSum.Decomposition.inductionOn ℳ with
  | zero =>
    rw [smul_zero, leftSMul_of_mem 𝒜 b (ℳ 0).zero_mem, smul_zero, smul_zero]
  | add v v' hv hv' => rw [smul_add, leftSMul_add, hv, hv', leftSMul_add, smul_add]
  | @homogeneous p v =>
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => rw [MulOpposite.op_zero, zero_smul, zero_smul, ← leftSMulLinear_apply, map_zero]
    | add a a' ha ha' => rw [MulOpposite.op_add, add_smul, leftSMul_add, ha, ha', add_smul]
    | @homogeneous j a =>
      rw [leftSMul_of_mem 𝒜 b v.2, leftSMul_of_mem 𝒜 b (hℳ p j v a v.2 a.2), smul_smul, smul_smul,
        ← MulOpposite.op_mul, ← MulOpposite.op_mul, mul_eq_signRingHom_mul a.2,
        signRingHom_signRingHom_of_even 𝒜 (c := p.natAbs) ?_ b]
      simp only [Nat.even_add, Int.natAbs_even, Int.even_sub, Int.even_coe_nat]
      tauto

end LeftAction

section DifferentialGradedModule

variable {R : Type u} {A : Type w} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} [IsDifferentialGradedAlgebra 𝒜 d]
  (U : DifferentialGradedModule.{u, w, t} (regradedDifferentialGradedAlgebra 𝒜 d))

/-- The Leibniz rule of a DG module for the left action of a homogeneous `b`:
$\partial(b\cdot v)=\partial(b)\cdot v+(-1)^{|b|}b\cdot\partial(v)$. -/
theorem d_leftSMul {i : ℕ} {b : A} (hb : b ∈ 𝒜 i) (v : U.M) :
    U.d (leftSMul 𝒜 U.grading b v) =
      leftSMul 𝒜 U.grading (d b) v + (-1 : R) ^ i • leftSMul 𝒜 U.grading b (U.d v) := by
  induction v using DirectSum.Decomposition.inductionOn U.grading with
  | zero => simp only [← leftSMulLinear_apply, map_zero, smul_zero, add_zero]
  | add v v' hv hv' =>
    simp only [← leftSMulLinear_apply, map_add, smul_add] at hv hv' ⊢
    rw [hv, hv']
    abel
  | @homogeneous p v =>
    have h : U.d (MulOpposite.op (signRingHom 𝒜 p.natAbs b) • (v : U.M)) =
        MulOpposite.op (signRingHom 𝒜 p.natAbs b) • U.d v +
          (p.negOnePow : ℤ) • MulOpposite.op (d (signRingHom 𝒜 p.natAbs b)) • (v : U.M) :=
      DifferentialGradedModule.leibniz_apply U p v v.2 _
    rw [← Int.cast_smul_eq_zsmul R, DifferentialGraded.intCast_negOnePow,
      differential_signRingHom_eq, MulOpposite.op_smul, smul_assoc, smul_smul,
      DifferentialGraded.gradedSign, ← pow_add, ← two_mul, (even_two_mul _).neg_one_pow,
      one_smul] at h
    rw [leftSMul_of_mem 𝒜 b v.2, leftSMul_of_mem 𝒜 (d b) v.2, h,
      leftSMul_of_mem_of_mem hb (U.d_mem p v v.2), signRingHom_of_mem 𝒜 _ i hb,
      MulOpposite.op_smul, smul_assoc, smul_smul, ← pow_add, add_comm]
    congr 2
    refine neg_one_pow_congr ?_
    simp only [Nat.even_add, Nat.even_mul, Int.natAbs_even, Int.even_add, Int.not_even_one]
    tauto

end DifferentialGradedModule

namespace GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [Ring P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}
  {M : Type w} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The Γ-derivations of homological degree `e` with values in `M`, as a submodule of the linear
maps $P\langle X\rangle\to M$ ([Avr98, Remark 6.2.2]). -/
def gammaDerivations (G : GradedDividedPowerPolynomial 𝒜 γ ι) (ℳ : ℤ → Submodule R M) (e : ℤ) :
    Submodule R (A →ₗ[R] M) where
  carrier := {ϑ | G.IsGammaDerivation ℳ e ϑ}
  add_mem' h h' := h.add h'
  zero_mem' := G.isGammaDerivation_zero ℳ e
  smul_mem' r ϑ h :=
    { map_coefficient p := by rw [LinearMap.smul_apply, h.map_coefficient, smul_zero]
      map_mem hx := Submodule.smul_mem _ r (h.map_mem hx)
      map_mul hx hy := by
        simp only [LinearMap.smul_apply, h.map_mul hx hy, smul_add, smul_comm r]
      map_dpow_generator j hj k hk := by
        simp only [LinearMap.smul_apply, h.map_dpow_generator j hj hk, smul_comm r] }

/-- The elements of `gammaDerivations` are the Γ-derivations. -/
theorem mem_gammaDerivations {G : GradedDividedPowerPolynomial 𝒜 γ ι} {ℳ : ℤ → Submodule R M}
    {e : ℤ} {ϑ : A →ₗ[R] M} : ϑ ∈ G.gammaDerivations ℳ e ↔ G.IsGammaDerivation ℳ e ϑ :=
  Iff.rfl

/-- The Γ-derivations are stable under the action $(b\alpha)(b')=b\,\alpha(b')$ of
$P\langle X\rangle$ on the target ([Avr98, Remark 6.2.2]): for `b` of homological degree `i` and a
Γ-derivation `ϑ` of homological degree `e`, the map $b\vartheta$ is a Γ-derivation of homological
degree `e + i`. -/
theorem IsGammaDerivation.leftSMulLinear_comp {G : GradedDividedPowerPolynomial 𝒜 γ ι}
    {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (hℳ : ∀ (p : ℤ) (i : ℕ) (v : M) (a : A), v ∈ ℳ p → a ∈ 𝒜 i →
      MulOpposite.op a • v ∈ ℳ (p - i)) {e : ℤ} {ϑ : A →ₗ[R] M} (h : G.IsGammaDerivation ℳ e ϑ)
    {i : ℕ} {b : A} (hb : b ∈ 𝒜 i) :
    G.IsGammaDerivation ℳ (e + i) (leftSMulLinear 𝒜 ℳ b ∘ₗ ϑ) where
  map_coefficient p := by rw [LinearMap.comp_apply, h.map_coefficient, map_zero]
  map_mem {m x} hx := by
    have h1 := leftSMul_mem hℳ hb (h.map_mem hx)
    rwa [sub_sub] at h1
  map_mul hx hy := by
    simp only [LinearMap.comp_apply, h.map_mul hx hy, map_add, map_smul]
    simp only [leftSMulLinear_apply, leftSMul_op_smul hℳ]
  map_dpow_generator j hj k hk := by
    simp only [LinearMap.comp_apply, h.map_dpow_generator j hj hk, leftSMulLinear_apply,
      leftSMul_op_smul hℳ]

end GradedDividedPowerPolynomial

end DividedPowers.TateResolution
