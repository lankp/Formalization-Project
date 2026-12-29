/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Linear equivalences over a second ring

## Main definitions

* `LinearEquiv.ofSMulComm`: from a `T`-linear equivalence `A ≃ₗ[T] C` and an additive equivalence
  `A ≃+ B`, an `R`-linear equivalence `B ≃ₗ[R] C`, if the elements of `R` act on `B` and `C` as
  elements of `T` do.
-/

@[expose] public section

namespace LinearEquiv

variable {T R A B C : Type*} [Semiring T] [Semiring R] [AddCommMonoid A] [AddCommMonoid B]
  [AddCommMonoid C] [Module T A] [Module T C] [Module R B] [Module R C]

/-- Let `e : A ≃+ B` and `g : A ≃ₗ[T] C`, where `B` and `C` are `R`-modules such that `r ∈ R` acts
on both as `a r ∈ T` does.  Then `g ∘ e⁻¹` is `R`-linear. -/
def ofSMulComm (e : A ≃+ B) (g : A ≃ₗ[T] C) (a : R → T) (he : ∀ r y, e (a r • y) = r • e y)
    (hg : ∀ r (c : C), a r • c = r • c) : B ≃ₗ[R] C :=
  AddEquiv.toLinearEquiv (e.symm.trans g.toAddEquiv) fun r x ↦ by
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [← he]
    simp [hg]

/-- The value of `LinearEquiv.ofSMulComm` at `e y` is `g y`. -/
@[simp]
theorem ofSMulComm_apply (e : A ≃+ B) (g : A ≃ₗ[T] C) (a : R → T)
    (he : ∀ r y, e (a r • y) = r • e y) (hg : ∀ r (c : C), a r • c = r • c) (y : A) :
    ofSMulComm e g a he hg (e y) = g y :=
  congrArg g (e.symm_apply_apply y)

end LinearEquiv
