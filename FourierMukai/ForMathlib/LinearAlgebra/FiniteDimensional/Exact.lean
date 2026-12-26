/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The dimension of the middle term of an exact sequence

If `A → B → C` is an exact sequence of vector spaces with `A` and `C` finite-dimensional, then
$\dim B \leq \dim A + \dim C$.

## Main results

* `Module.finrank_le_add_of_exact`: the inequality above.

## Tags

exact sequence, dimension
-/

public section

namespace Module

variable {K A B C : Type*} [DivisionRing K] [AddCommGroup A] [Module K A] [AddCommGroup B]
  [Module K B] [AddCommGroup C] [Module K C]

/-- If `A → B → C` is exact and `A`, `C` are finite-dimensional, then
$\dim B \leq \dim A + \dim C$.

Over a field this is part of AxiomMath's
`Stacks.KunnethLowDegree.finiteDimensional_and_finrank_le_of_exact`; it is proved here from
Mathlib alone, for a division ring, so that it needs none of the geometry which that module
imports. -/
theorem finrank_le_add_of_exact [FiniteDimensional K A] [FiniteDimensional K C]
    {a : A →ₗ[K] B} {b : B →ₗ[K] C} (hab : Function.Exact a b) :
    finrank K B ≤ finrank K A + finrank K C := by
  have hrange : Function.Exact a b.rangeRestrict := fun y ↦ by
    rw [← hab y]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  have : FiniteDimensional K B := Module.Finite.of_exact hrange b.surjective_rangeRestrict
  rw [← b.finrank_range_add_finrank_ker, add_comm, LinearMap.exact_iff.1 hab]
  exact add_le_add a.finrank_range_le (Submodule.finrank_le _)

end Module
