/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.Properties.Excellent

/-!
# Excellent schemes over the rational numbers

## Main definitions

* `AlgebraicGeometry.IsExcellentOverRat`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The scheme `W` is excellent and over `ℚ`, the standing assumption of [Lan26m, Definition 9.9] on
a normal Noetherian scheme.  A scheme is over `ℚ` in one way at most, so this is a property; for a
scheme seen as an algebraic space it is `FourierMukai.AlgebraicSpace.IsOverRat`, by
`FourierMukai.AlgebraicSpace.isOverRat_yonedaSpace_iff`. -/
structure IsExcellentOverRat (W : Scheme.{u}) : Prop where
  /-- The scheme is excellent. -/
  isExcellent : IsExcellentScheme W
  /-- The scheme has a morphism to the spectrum of `ℚ`. -/
  over_rat : Nonempty (W ⟶ Spec (.of (ULift.{u} ℚ)))

end AlgebraicGeometry
