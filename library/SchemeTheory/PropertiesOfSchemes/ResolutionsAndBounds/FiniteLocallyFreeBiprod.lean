/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/FiniteLocallyFreeBiprod.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.FiniteLocallyFreeBiproduct
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.HomotopyCategory.Triangulated
public import Preliminaries.DerivedCategories.Localization.IndexCategory
public import Preliminaries.DerivedCategories.Localization.Resolutions
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.PropertiesOfSchemes.RestrictFree

/-!
# Biproducts of finite locally free modules on a scheme

## Main results

* `AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_biprod`: the biproduct of two finite locally
  free modules on a scheme is finite locally free.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 0FZ0](https://stacks.math.columbia.edu/tag/0FZ0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.SheafOfModules

variable {X : Scheme.{u}}

/-- The biproduct of two finite locally free modules on a scheme is finite locally free. -/
theorem isFiniteLocallyFree_biprod (M N : SheafOfModules.{u} X.ringCatSheaf)
    [IsFiniteLocallyFree (R := X.ringCatSheaf) M]
    [IsFiniteLocallyFree (R := X.ringCatSheaf) N] :
    IsFiniteLocallyFree (R := X.ringCatSheaf) (M ⊞ N) :=
  DCAG.Perfect.BoundedLocallyFreeComplexes.isFiniteLocallyFree_biprod
    (Y := X.toRingedSpace) M N (hM := ‹_›) (hN := ‹_›)

end AlgebraicGeometry.SheafOfModules
