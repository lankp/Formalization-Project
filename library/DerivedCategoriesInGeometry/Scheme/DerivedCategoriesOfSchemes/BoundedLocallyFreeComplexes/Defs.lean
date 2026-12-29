/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/BoundedLocallyFreeComplexes/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.DerivedCategories.HomotopyCategory.Minus
public import Preliminaries.DerivedCategories.Quotient
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# The resolution property and perfect complexes

Let `X` be a scheme. This file defines the homotopy category `K^b(A)` of bounded complexes of
finite locally free `O_X`-modules, the full subcategory `D_perf(O_X)` of perfect objects of the
derived category, and the system of quasi-isomorphisms of `K^b(A)`.

## Main definitions

* `DCAG.Perfect.BoundedLocallyFreeComplexes.PerfectDerivedCategory`: the category
  `D_perf(O_X)`.

## Main results

* `DCAG.Perfect.BoundedLocallyFreeComplexes.perfectDerivedProperty_isClosedUnderIsomorphisms`:
  perfect objects form a strictly full subcategory of the derived category.

## References

* [Stacks Project, Tag 0F8I](https://stacks.math.columbia.edu/tag/0F8I)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace StrictlyPerfect
  DCAG.Cohomology.PerfectComplexes

universe u d

namespace DCAG.Perfect.BoundedLocallyFreeComplexes

/-! ### The categories `K^b(A)` and `D_perf(O_X)` -/

section Scheme

attribute [local instance] HasDerivedCategory.standard

/-- The full subcategory `D_perf(O_X)` of perfect objects of the derived category. -/
@[stacks 0F8I "the category of perfect objects"]
abbrev PerfectDerivedCategory (X : Scheme.{u}) :=
  ObjectProperty.FullSubcategory
    (fun K : DerivedCategory X.Modules => IsPerfect (X := X.toRingedSpace) K)

/-- **Perfect objects form a strictly full subcategory of `D(O_X)`.** -/
@[stacks 0F8I "perfect objects are closed under isomorphism",
  stacks 0FDG "(1) D_perf(𝒪_X) is STRICTLY FULL in D(𝒪_X) — the first of the three adjectives \
Definition 0FDG (1) attaches to the subcategory whose K-group it names. The definitional clause \
itself is `AlgebraicGeometry.PerfectKZero`"]
instance perfectDerivedProperty_isClosedUnderIsomorphisms (X : Scheme.{u}) :
    ObjectProperty.IsClosedUnderIsomorphisms
      (fun K : DerivedCategory X.Modules => IsPerfect (X := X.toRingedSpace) K) :=
  @isClosedUnderIsomorphisms_isPerfect.{u, u, u + 1} X.toRingedSpace inferInstance

end Scheme

end DCAG.Perfect.BoundedLocallyFreeComplexes

end
