/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/LinearityOverASurjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Algebra.Basic

/-!
# Linearity over a surjective homomorphism of rings

Let `R ⟶ S` be a surjective homomorphism of rings, `P` an `R`-module, `Q` an `S`-module and `Θ : P ≃
Q` an additive isomorphism with `Θ(a p) = a Θ(p)` for `a ∈ R`. The composite of `Θ⁻¹` with an
`R`-linear isomorphism from `P` to an `S`-module is `S`-linear.

## Main definitions

* `DCAG.Module.LinearEquiv.ofSemilinearAddEquiv`: this `S`-linear isomorphism.

## Implementation notes

The stalk of a sheaf of modules over a quotient of the sheaf of rings has its two module structures
on two types that are equal only after unfolding. So neither `IsScalarTower` nor
`LinearMap.extendScalarsOfSurjective` applies to it.
-/

@[expose] public section

namespace DCAG.Module

universe u v w

variable {R : Type u} {S : Type v} {P Q N : Type w}
  [CommSemiring R] [Semiring S] [Algebra R S]
  [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module S Q]
  [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- If `Θ(a p) = a Θ(p)` for all `a ∈ R`, then `Θ⁻¹(a q) = a Θ⁻¹(q)`. -/
theorem symm_smul_of_semilinear (Θ : P ≃+ Q)
    (hΘ : ∀ (a : R) (p : P), Θ (a • p) = algebraMap R S a • Θ p) (a : R) (q : Q) :
    Θ.symm (algebraMap R S a • q) = a • Θ.symm q := by
  refine Θ.injective ?_
  rw [Θ.apply_symm_apply, hΘ, Θ.apply_symm_apply]

/-- The composite of `Θ⁻¹` with an `R`-linear isomorphism to an `S`-module commutes with the scalars
of `S`. -/
theorem comp_symm_smul_of_semilinear (hs : Function.Surjective (algebraMap R S)) (Θ : P ≃+ Q)
    (hΘ : ∀ (a : R) (p : P), Θ (a • p) = algebraMap R S a • Θ p) (e : P ≃ₗ[R] N) (s : S) (q : Q) :
    e (Θ.symm (s • q)) = s • e (Θ.symm q) := by
  obtain ⟨a, rfl⟩ := hs s
  rw [symm_smul_of_semilinear Θ hΘ, e.map_smul, algebraMap_smul]

/-- The `S`-linear isomorphism `e ∘ Θ⁻¹`, where `Θ : P ≃ Q` is additive with `Θ(a p) = a Θ(p)` for
`a ∈ R`, `e : P ≃ N` is `R`-linear, and `R ⟶ S` is surjective. -/
def LinearEquiv.ofSemilinearAddEquiv (hs : Function.Surjective (algebraMap R S)) (Θ : P ≃+ Q)
    (hΘ : ∀ (a : R) (p : P), Θ (a • p) = algebraMap R S a • Θ p) (e : P ≃ₗ[R] N) : Q ≃ₗ[S] N where
  __ := Θ.symm.trans e.toAddEquiv
  map_smul' := comp_symm_smul_of_semilinear hs Θ hΘ e

/-- The isomorphism `e ∘ Θ⁻¹` on elements. -/
@[simp]
theorem LinearEquiv.ofSemilinearAddEquiv_apply (hs : Function.Surjective (algebraMap R S))
    (Θ : P ≃+ Q) (hΘ : ∀ (a : R) (p : P), Θ (a • p) = algebraMap R S a • Θ p) (e : P ≃ₗ[R] N)
    (q : Q) : LinearEquiv.ofSemilinearAddEquiv hs Θ hΘ e q = e (Θ.symm q) := rfl

/-- The inverse of the isomorphism `e ∘ Θ⁻¹` on elements. -/
@[simp]
theorem LinearEquiv.ofSemilinearAddEquiv_symm_apply (hs : Function.Surjective (algebraMap R S))
    (Θ : P ≃+ Q) (hΘ : ∀ (a : R) (p : P), Θ (a • p) = algebraMap R S a • Θ p) (e : P ≃ₗ[R] N)
    (n : N) : (LinearEquiv.ofSemilinearAddEquiv hs Θ hΘ e).symm n = Θ (e.symm n) := rfl

end DCAG.Module
