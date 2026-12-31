/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/BoundedLocallyFreeComplexes/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.Quotient
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree

/-!
# The category of perfect objects on a scheme

Let `X` be a scheme. This file defines the full subcategory `D_perf(𝒪_X)` of perfect objects of
`D(𝒪_X)` and shows that it is closed under isomorphisms.

## Main definitions

* `DCAG.Perfect.BoundedLocallyFreeComplexes.PerfectDerivedCategory`: the category
  `D_perf(O_X)`.

## Main results

* `DCAG.Perfect.BoundedLocallyFreeComplexes.perfectDerivedProperty_isClosedUnderIsomorphisms`:
  perfect objects form a strictly full subcategory of the derived category.

## References

* [Stacks, Tag 0F8I](https://stacks.math.columbia.edu/tag/0F8I)
* [Stacks, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace StrictlyPerfect
  DCAG.Cohomology.PerfectComplexes

universe u d

namespace DCAG.Perfect.BoundedLocallyFreeComplexes

/-! ### The category `D_perf(𝒪_X)` -/

section Scheme

attribute [local instance] HasDerivedCategory.standard

/-- The full subcategory `D_perf(O_X)` of perfect objects of the derived category. -/
@[stacks 0F8I "the category of perfect objects"]
abbrev PerfectDerivedCategory (X : Scheme.{u}) :=
  ObjectProperty.FullSubcategory
    (fun K : DerivedCategory X.Modules ↦ IsPerfect (X := X.toRingedSpace) K)

/-- Perfect objects form a strictly full subcategory of `D(O_X)`. -/
@[stacks 0F8I "perfect objects are closed under isomorphism",
  stacks 0FDG "(1), strictly full"]
instance perfectDerivedProperty_isClosedUnderIsomorphisms (X : Scheme.{u}) :
    ObjectProperty.IsClosedUnderIsomorphisms
      (fun K : DerivedCategory X.Modules ↦ IsPerfect (X := X.toRingedSpace) K) :=
  @isClosedUnderIsomorphisms_isPerfect.{u, u, u + 1} X.toRingedSpace inferInstance

end Scheme

end DCAG.Perfect.BoundedLocallyFreeComplexes
