/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/BoundedLocallyFreeComplexes/CanonicalFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TriangulatedSubcategory
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The perfect objects form a triangulated subcategory

Let `X` be a scheme. The perfect objects of `D(𝒪_X)` form a triangulated subcategory
([Stacks, Tag 0F8I], [Stacks, Tag 0FDG]).

## Main results

* `DCAG.Perfect.BoundedLocallyFreeComplexes.perfectDerivedProperty_isTriangulated`: the property
  of being perfect is a triangulated object property.

## References

* [Stacks, Tag 0F8I](https://stacks.math.columbia.edu/tag/0F8I)
* [Stacks, Tag 0FDG](https://stacks.math.columbia.edu/tag/0FDG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open DCAG.Cohomology.PerfectComplexes

universe u

namespace DCAG.Perfect.BoundedLocallyFreeComplexes

section Scheme

attribute [local instance] HasDerivedCategory.standard

/-- The perfect objects form a triangulated subcategory of `D(𝒪_X)`. -/
@[stacks 0F8I "perfect objects form a triangulated subcategory",
  stacks 0FDG "(1), triangulated",
  sga "6 I 5.8.4" "special case",
  sga "6 III 4.2" "Identity-morphism case"]
instance perfectDerivedProperty_isTriangulated (X : Scheme.{u}) :
    (show ObjectProperty (DerivedCategory X.Modules) from
      fun K ↦ IsPerfect (X := X.toRingedSpace) K).IsTriangulated :=
  @DCAG.Cohomology.PerfectTriangulatedSubcategory.isTriangulated_isPerfect.{u, u + 1}
    X.toRingedSpace inferInstance

end Scheme

end DCAG.Perfect.BoundedLocallyFreeComplexes
