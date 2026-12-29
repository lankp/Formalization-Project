/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/BoundedLocallyFreeComplexes/CanonicalFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import SchemeTheory.PropertiesOfSchemes.RestrictFree
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TriangulatedSubcategory
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Triangulated
import Preliminaries.Tags.EgaSgaAttribute

/-!
# `D_perf(O_X)` is triangulated, and `K^b(A) ⥤ D_perf(O_X)` is exact

The perfect objects of the derived category of a scheme form a triangulated subcategory of
`D(O_X)`, and the canonical functor `K^b(A) ⥤ D_perf(O_X)` of Tag 0F8I is exact.

## Main results

* `DCAG.Perfect.BoundedLocallyFreeComplexes.perfectDerivedProperty_isTriangulated`: the property
  of being perfect is a triangulated object property.

## Implementation notes

Nothing in the first result is special to schemes: the statement is
`DCAG.Cohomology.PerfectTriangulatedSubcategory.isTriangulated_isPerfect` on the ringed space
underlying `X`, at the standard derived-category universe that the rest of Tag 0F8I also uses.
The universe arguments are written out because the level of the derived-category instance is a
`max` that unification will not read off the value.

## References

* [Stacks Project, Tag 0F8I](https://stacks.math.columbia.edu/tag/0F8I)
* [Stacks Project, Tag 0FDG](https://stacks.math.columbia.edu/tag/0FDG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open DCAG.Cohomology.PerfectComplexes

universe u

namespace DCAG.Perfect.BoundedLocallyFreeComplexes

section Scheme

attribute [local instance] HasDerivedCategory.standard

/-- **Perfect objects form a triangulated subcategory of `D(O_X)`.** This is the ringed-space
statement `DCAG.Cohomology.PerfectTriangulatedSubcategory.isTriangulated_isPerfect`, read on the
ringed space underlying `X`. -/
@[stacks 0F8I "perfect objects form a triangulated subcategory",
  stacks 0FDG "(1) D_perf(𝒪_X) is TRIANGULATED in D(𝒪_X) — the adjective of Definition 0FDG (1) \
that makes `K₀` of the subcategory defined at all, `CategoryTheory.Pretriangulated.K0` taking a \
`[Pretriangulated]` instance. The definitional clause itself is \
`AlgebraicGeometry.PerfectKZero`",
  sga "6 I 5.8.4" "special case",
  sga "6 III 4.2" "Identity-morphism case"]
instance perfectDerivedProperty_isTriangulated (X : Scheme.{u}) :
    (show ObjectProperty (DerivedCategory X.Modules) from
      fun K => IsPerfect (X := X.toRingedSpace) K).IsTriangulated :=
  @DCAG.Cohomology.PerfectTriangulatedSubcategory.isTriangulated_isPerfect.{u, u + 1}
    X.toRingedSpace inferInstance

end Scheme

end DCAG.Perfect.BoundedLocallyFreeComplexes

end

/-!
## The canonical functor `K^b(A) ⥤ D_perf(O_X)` is exact

The canonical functor `DCAG.Perfect.BoundedLocallyFreeComplexes.perfectComplexFunctor` lands in
`D_perf(O_X)`, which `perfectDerivedProperty_isTriangulated` shows is a triangulated subcategory
of `D(O_X)`; this section shows that the canonical functor is exact.

The canonical functor is `CategoryTheory.ObjectProperty.lift` of the composite
`K^b(A) ⥤ K(O_X) ⥤ D(O_X)` along the perfectness of its values, so its exactness is
`CategoryTheory.ObjectProperty.isTriangulated_lift` once that composite is known exact — the
inclusion of a triangulated subcategory is exact and `DerivedCategory.Qh` is a localization
functor of a pre-triangulated category.

Both the commutation with the shift and the exactness have to be stated for the functor as
`DCAG.Perfect.BoundedLocallyFreeComplexes.perfectComplexFunctor`, which is a `def`; instance
search works at reducible transparency and so cannot apply the
`CategoryTheory.ObjectProperty.lift` instances through it.
Each is therefore obtained by unfolding the definition and naming the Mathlib instance at the
arguments of this file, the commutation first because the statement of exactness mentions it.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace StrictlyPerfect
  DCAG.Cohomology.PerfectComplexes

universe u

end
