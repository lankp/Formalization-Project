/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Preliminaries.Tags.Attribute
public import SchemeTheory.PropertiesOfSchemes.ExcellentOverRat.Defs

/-!
# Schemes of finite type over an excellent scheme over the rational numbers

## Main results

* `AlgebraicGeometry.IsExcellentOverRat.of_locallyOfFiniteType`: a scheme locally of finite type
  over an excellent scheme over `ℚ` is an excellent scheme over `ℚ`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
* [Stacks Project, Tag 0HAC](https://stacks.math.columbia.edu/tag/0HAC)
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Definition 9.9 (1)** (`def:pairs`), the source of `h` is excellent.

Source statement: "Let $h\colon Y \to W$ be a proper birational morphism with $Y$ normal.  Then $Y$
is excellent [Stacks, Tag 0HAC]."

Here `W` is an excellent scheme over `ℚ`, and `h` need only be locally of finite type; a proper
morphism is.  The scheme `Y` is also over `ℚ`.  That `Y` is excellent is AxiomMath's
`AlgebraicGeometry.isQuasiExcellentScheme_and_isExcellentScheme_of_locallyOfFiniteType`
([Stacks, Tag 0HAC]). -/
@[paper Lan26m "def:pairs" "(1, excellent)"]
theorem IsExcellentOverRat.of_locallyOfFiniteType {Y W : Scheme.{u}} (hW : IsExcellentOverRat W)
    (h : Y ⟶ W) [LocallyOfFiniteType h] : IsExcellentOverRat Y where
  isExcellent :=
    (isQuasiExcellentScheme_and_isExcellentScheme_of_locallyOfFiniteType h).2 hW.isExcellent
  over_rat := hW.over_rat.map (h ≫ ·)

end AlgebraicGeometry
