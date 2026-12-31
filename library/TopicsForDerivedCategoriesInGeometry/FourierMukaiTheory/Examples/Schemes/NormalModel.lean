/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Preliminaries.Topology.Specialization.Lifting
import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import SchemeTheory.Divisors.BirationalTransform.Basic

/-!
# A normal integral scheme as a model of itself

A normal integral scheme is a model of itself.  Every prime divisor is its own birational transform,
and none is exceptional.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definitions 10.3
  and 10.7.

## Tags

normal model, birational transform
-/

open AlgebraicGeometry AlgebraicGeometry.NormalModel Order

universe u

namespace DCAG.Examples

variable (X : Scheme.{u}) [IsNormal X] [IsIntegral X]

/-- A normal integral scheme has a model. -/
example : Nonempty (NormalModel X) := ⟨.self X⟩

/-- A prime divisor of a model is its own birational transform. -/
example (V : NormalModel X) {y : V.scheme} (hy : coheight y = 1) : IsBirationalTransform y y :=
  ⟨hy, hy, rfl⟩

/-- No prime divisor of `X` is exceptional over `X`. -/
example {y : X} : ¬ (NormalModel.self X).IsExceptionalOverBase y := by
  rintro ⟨hy, h2⟩
  have h : (2 : ℕ∞) ≤ coheight y := h2
  rw [show coheight y = 1 from hy] at h
  exact absurd h (by decide)

end DCAG.Examples
