/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# The Krull dimension of a ring of finite Krull dimension is a natural number

## Main results

* `exists_natCast_eq_ringKrullDim`: a ring of finite Krull dimension has `ringKrullDim R = m`
  for a natural number `m`.

## Tags

Krull dimension
-/

public section

/-- The Krull dimension of a ring of finite Krull dimension is a natural number. -/
theorem exists_natCast_eq_ringKrullDim (R : Type*) [CommSemiring R] [FiniteRingKrullDim R] :
    ∃ m : ℕ, ringKrullDim R = m := by
  generalize hx : ringKrullDim R = x
  have h1 : x ≠ ⊥ := hx ▸ ringKrullDim_ne_bot
  have h2 : x ≠ ⊤ := hx ▸ ringKrullDim_ne_top
  lift x to ℕ∞ using h1
  lift x to ℕ using by simpa using h2
  exact ⟨x, rfl⟩
