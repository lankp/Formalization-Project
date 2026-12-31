/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Properties.Excellent

/-!
# Local rings of excellent schemes

## Main results

* `AlgebraicGeometry.IsExcellentScheme.isExcellent_stalk`: the local rings of an excellent scheme
  are excellent.

## Tags

excellent scheme, local ring
-/

public section

universe u

namespace AlgebraicGeometry

/-- The local rings of an excellent scheme are excellent. -/
theorem IsExcellentScheme.isExcellent_stalk {X : Scheme.{u}} (hX : IsExcellentScheme X) (x : X) :
    IsExcellent (X.presheaf.stalk x) := by
  obtain ⟨U, hx, hU⟩ := hX x
  let : Algebra Γ(X, U.1) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  have := U.2.isLocalization_stalk ⟨x, hx⟩
  have := Algebra.EssFiniteType.of_isLocalization (X.presheaf.stalk x)
    (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  exact (isQuasiExcellent_and_isExcellent_of_essFiniteType (R := Γ(X, U.1))).2 hU

end AlgebraicGeometry
