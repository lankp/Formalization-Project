/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# The fibres of a proper morphism

The fibre of a proper morphism of schemes over a point is proper over the residue field.

## Tags

fibre, proper morphism
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- The fibre of a proper morphism over a point is proper over the residue field. -/
instance Scheme.Hom.isProper_fiberToSpecResidueField {V X : Scheme.{u}} (h : V ⟶ X) [IsProper h]
    (w : X) : IsProper (h.fiberToSpecResidueField w) :=
  inferInstanceAs (IsProper (pullback.snd h (X.fromSpecResidueField w)))

end AlgebraicGeometry
