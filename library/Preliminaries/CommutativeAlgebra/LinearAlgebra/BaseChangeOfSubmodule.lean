/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Induction on the elements of the base change of a submodule

## Main results

* `Submodule.baseChange_induction`: a property of the elements of the base change $S N$ in
  $S \otimes_R M$ of a submodule $N$ of $M$ that is additive and holds for the tensors $s \otimes m$
  with $m$ in $N$ holds for all elements.

## Tags

base change, submodule, tensor product
-/

public section

open TensorProduct

namespace Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] (N : Submodule R M)
  (S : Type*) [CommSemiring S] [Algebra R S]

/-- Induction on an element of the base change of a submodule. -/
theorem baseChange_induction {p : S ⊗[R] M → Prop} (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (htmul : ∀ s : S, ∀ m ∈ N, p (s ⊗ₜ m))
    {x : S ⊗[R] M} (hx : x ∈ N.baseChange S) : p x := by
  suffices h : ∀ s : S, p (s • x) by simpa using h 1
  rw [baseChange_eq_span] at hx
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    exact fun s ↦ by simpa [smul_tmul'] using htmul s m hm
  | zero => exact fun s ↦ by simpa using h0
  | add x y _ _ hx hy => exact fun s ↦ by simpa using hadd _ _ (hx s) (hy s)
  | smul t x _ hx => exact fun s ↦ by simpa [smul_smul] using hx (s * t)

end Submodule
