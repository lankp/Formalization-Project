/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Transport of bilinear maps along linear equivalences

## Main results

* `LinearEquiv.apply_arrowCongr_arrowCongr_symm`: the value of the bilinear map obtained from
  `b : A' →ₗ[R] B' →ₗ[R] C'` by transport along equivalences `A ≃ A'`, `B ≃ B'`, `C ≃ C'`.
-/

public section

namespace LinearEquiv

variable {R A A' B B' C C' : Type*} [CommSemiring R] [AddCommMonoid A] [AddCommMonoid A']
  [AddCommMonoid B] [AddCommMonoid B'] [AddCommMonoid C] [AddCommMonoid C'] [Module R A]
  [Module R A'] [Module R B] [Module R B'] [Module R C] [Module R C']

/-- The bilinear map `A →ₗ[R] B →ₗ[R] C` obtained from `b : A' →ₗ[R] B' →ₗ[R] C'` by transport
along `e₁ : A ≃ₗ[R] A'`, `e₂ : B ≃ₗ[R] B'` and `e₃ : C ≃ₗ[R] C'` commutes with `b`. -/
theorem apply_arrowCongr_arrowCongr_symm (e₁ : A ≃ₗ[R] A') (e₂ : B ≃ₗ[R] B') (e₃ : C ≃ₗ[R] C')
    (b : A' →ₗ[R] B' →ₗ[R] C') (x : A) (y : B) :
    e₃ ((e₁.arrowCongr (e₂.arrowCongr e₃)).symm b x y) = b (e₁ x) (e₂ y) :=
  e₃.apply_symm_apply _

end LinearEquiv
