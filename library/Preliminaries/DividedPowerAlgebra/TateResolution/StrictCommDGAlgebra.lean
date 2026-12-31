/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.DividedPowerAlgebra.TateResolution.Basic
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Preliminaries.CommutativeAlgebra.LinearAlgebra.BaseChangeOfSubmodule
public import Preliminaries.DividedPowerAlgebra.TateResolution.Homology.GradedAlgebra

/-!
# Strictly graded-commutative differential graded algebras and their base change

This file bundles the differential graded algebras over a commutative ring that are graded by the
natural numbers, strictly graded-commutative ($ab=(-1)^{|a||b|}ba$, and $a^2=0$ for $|a|$ odd) and
have a differential of degree $-1$ ([Avr98, §1.3 and §2.1]), and constructs the base change
$S \otimes_R A$.

## Main definitions

* `DividedPowers.TateResolution.StrictCommDGAlgebra`: a strictly graded-commutative differential
  graded algebra over a commutative ring.
* `DividedPowers.TateResolution.StrictCommDGAlgebra.baseChange`: the base change
  $S \otimes_R A$ along an algebra $S$ over $R$.

## Implementation notes

AxiomMath's `TateDatum` is such an algebra together with compatible divided powers.  The grading
of the base change is Mathlib's `GradedAlgebra.baseChange`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, §1.3, §2.1 and Theorem 6.1.8.

## Tags

differential graded algebra, base change
-/

@[expose] public section

open TensorProduct

namespace DividedPowers.TateResolution

universe u v w

/-- A strictly graded-commutative differential graded algebra over a commutative ring `R`, graded by
the natural numbers, with a differential of degree $-1$ ([Avr98, §1.3]). -/
structure StrictCommDGAlgebra (R : Type u) [CommRing R] where
  /-- The underlying type. -/
  carrier : Type v
  /-- The ring structure. -/
  [ring : Ring carrier]
  /-- The algebra structure over `R`. -/
  [algebra : Algebra R carrier]
  /-- The homogeneous pieces. -/
  grade : ℕ → Submodule R carrier
  /-- The pieces form a grading of the algebra. -/
  [graded : GradedAlgebra grade]
  /-- The algebra is strictly graded-commutative. -/
  [strict : IsStrictlyGradedComm grade]
  /-- The differential. -/
  differential : carrier →ₗ[R] carrier
  /-- The differential has degree $-1$, square zero, and satisfies the Leibniz rule. -/
  [dga : IsDifferentialGradedAlgebra grade differential]

namespace StrictCommDGAlgebra

attribute [instance] ring algebra graded strict dga

/-! ### Projectivity -/

/-- A graded algebra is projective if and only if all its homogeneous pieces are. -/
theorem projective_carrier_iff {R : Type u} [CommRing R] (B : StrictCommDGAlgebra.{u, v} R) :
    Module.Projective R B.carrier ↔ ∀ n, Module.Projective R (B.grade n) :=
  ⟨fun _ ↦ Module.Projective.directSum_iff.1
    (.of_equiv (DirectSum.decomposeLinearEquiv B.grade)),
    fun _ ↦ .of_equiv (DirectSum.decomposeLinearEquiv B.grade).symm⟩

/-! ### Base change -/

section BaseChange

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  (S : Type w) [CommRing S] [Algebra R S]

/-- The base change of a strictly graded-commutative algebra is strictly graded-commutative. -/
theorem isStrictlyGradedComm_baseChange [IsStrictlyGradedComm 𝒜] :
    IsStrictlyGradedComm fun n ↦ (𝒜 n).baseChange S := by
  have hcomm : ∀ {i j : ℕ} {x y : S ⊗[R] A}, x ∈ (𝒜 i).baseChange S → y ∈ (𝒜 j).baseChange S →
      x * y = (-1 : S) ^ (i * j) • (y * x) := by
    intro i j x y hx hy
    refine Submodule.baseChange_induction _ S (p := fun x ↦ x * y = (-1 : S) ^ (i * j) • (y * x))
      (by simp) (fun x x' h h' ↦ by rw [add_mul, mul_add, smul_add, h, h']) (fun s a ha ↦ ?_) hx
    refine Submodule.baseChange_induction _ S
      (p := fun y ↦ (s ⊗ₜ[R] a) * y = (-1 : S) ^ (i * j) • (y * (s ⊗ₜ[R] a)))
      (by simp) (fun y y' h h' ↦ by rw [add_mul, mul_add, smul_add, h, h']) (fun t b hb ↦ ?_) hy
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      IsStrictlyGradedComm.graded_comm (𝒜 := 𝒜) ha hb, mul_comm s t, tmul_smul,
      ← algebraMap_smul S ((-1 : R) ^ (i * j)), map_pow, map_neg, map_one]
  refine ⟨hcomm, fun {d x} hx ↦ ?_⟩
  refine (Submodule.baseChange_induction _ S
    (p := fun x ↦ x ∈ (𝒜 (2 * d + 1)).baseChange S ∧ x ^ 2 = 0) ⟨zero_mem _, by simp⟩
    (fun x y hx hy ↦ ⟨add_mem hx.1 hy.1, ?_⟩)
    (fun s a ha ↦ ⟨Submodule.tmul_mem_baseChange_of_mem s ha, ?_⟩) hx).2
  · have h := hcomm hx.1 hy.1
    rw [Odd.neg_one_pow (by simp [Nat.odd_mul]), neg_one_smul] at h
    have hxx := hx.2
    have hyy := hy.2
    rw [pow_two] at hxx hyy ⊢
    rw [add_mul, mul_add, mul_add, hxx, hyy, h]
    abel
  · rw [pow_two, Algebra.TensorProduct.tmul_mul_tmul, ← pow_two a,
      IsStrictlyGradedComm.odd_sq_zero (𝒜 := 𝒜) ha, tmul_zero]

/-- The base change of a differential is a differential. -/
theorem isDifferentialGradedAlgebra_baseChange [GradedAlgebra 𝒜] (dA : A →ₗ[R] A)
    [IsDifferentialGradedAlgebra 𝒜 dA] :
    IsDifferentialGradedAlgebra (fun n ↦ (𝒜 n).baseChange S) (dA.baseChange S) where
  d_grade_zero hx := Submodule.baseChange_induction _ S (p := fun x ↦ dA.baseChange S x = 0)
    (map_zero _) (fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero]) (fun s a ha ↦ by
      rw [LinearMap.baseChange_tmul, IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := dA) ha,
        tmul_zero]) hx
  d_mem {n x} hx := Submodule.baseChange_induction _ S
    (p := fun x ↦ dA.baseChange S x ∈ (𝒜 n).baseChange S)
    (by rw [map_zero]; exact zero_mem _) (fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun s a ha ↦ by
      rw [LinearMap.baseChange_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem s (IsDifferentialGradedAlgebra.d_mem ha)) hx
  d_sq_zero x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul s a =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜) (d := dA), tmul_zero]
  leibniz {i j x y} hx hy := by
    refine Submodule.baseChange_induction _ S (p := fun x ↦ dA.baseChange S (x * y) =
      dA.baseChange S x * y + (-1 : S) ^ i • (x * dA.baseChange S y)) (by simp)
      (fun x x' h h' ↦ by rw [add_mul, map_add, h, h', map_add, add_mul, add_mul, smul_add]; abel)
      (fun s a ha ↦ ?_) hx
    refine Submodule.baseChange_induction _ S (p := fun y ↦ dA.baseChange S ((s ⊗ₜ[R] a) * y) =
      dA.baseChange S (s ⊗ₜ[R] a) * y + (-1 : S) ^ i • ((s ⊗ₜ[R] a) * dA.baseChange S y)) (by simp)
      (fun y y' h h' ↦ by rw [mul_add, map_add, h, h', map_add, mul_add, mul_add, smul_add]; abel)
      (fun t b hb ↦ ?_) hy
    simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul]
    rw [IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) (d := dA) ha hb, tmul_add, tmul_smul,
      ← algebraMap_smul S ((-1 : R) ^ i), map_pow, map_neg, map_one]

/-- The base change $S \otimes_R A$ of a differential graded algebra. -/
noncomputable def baseChange (B : StrictCommDGAlgebra.{u, v} R) :
    StrictCommDGAlgebra.{w, max w v} S where
  carrier := S ⊗[R] B.carrier
  grade n := (B.grade n).baseChange S
  strict := isStrictlyGradedComm_baseChange B.grade S
  differential := B.differential.baseChange S
  dga := isDifferentialGradedAlgebra_baseChange B.grade S B.differential

end BaseChange

end StrictCommDGAlgebra

end DividedPowers.TateResolution
