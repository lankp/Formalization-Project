/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteLocallyFreeBiprod
public import SchemeTheory.WeilCohomologyTheories.WeilCohomology.ChernClasses.InvertibleSubSplitting

/-!
# The sum of two invertible modules

## Main results

* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_biprod_of_isInvertible`: the sum of
  two invertible modules has rank two.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The sum of two invertible modules is finite locally free of rank two. -/
theorem isFiniteLocallyFreeOfRank_biprod_of_isInvertible {X : Scheme.{u}} (L M : X.Modules)
    (hL : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L)
    (hM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property M) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (L ⊞ M : X.Modules) 2 := by
  have h1 := (DCAG.InvertibleRankOneScheme.stacksIsInvertible_iff_isFiniteLocallyFreeOfRank_one
    X L).mp ((DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hL)
  have h2 := (DCAG.InvertibleRankOneScheme.stacksIsInvertible_iff_isFiniteLocallyFreeOfRank_one
    X M).mp ((DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hM)
  have := h1.isFiniteLocallyFree
  have := h2.isFiniteLocallyFree
  let Z := ShortComplex.mk (biprod.inl : L ⟶ L ⊞ M) biprod.snd (by simp)
  have hs : Z.Splitting := ShortComplex.Splitting.ofHasBinaryBiproduct L M
  exact DCAG.WeilCohomology.isFiniteLocallyFreeOfRank_X₂_of_shortExact Z hs.shortExact 1 1 h1 h2
    (AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_biprod L M)

end AlgebraicGeometry.Scheme.Modules
