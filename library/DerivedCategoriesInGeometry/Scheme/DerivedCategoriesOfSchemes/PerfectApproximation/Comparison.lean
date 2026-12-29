/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PerfectApproximation/Comparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.OneStepReduction

/-!
# Comparison of the two encodings of perfectness and of perfect approximation

Perfectness of a complex of `𝒪_X`-modules and of an object of the derived category is defined
twice, once at coinciding space, ring and module universes and once at an independent module
universe; the two definitions agree where both are defined. The same holds for the perfect
approximation condition on a triple `(T, E, m)` and for approximation by perfect complexes on a
scheme.

## Main results

* `DCAG.Cohomology.PerfectComplexes.isPerfectComplex_iff_ringedSpace` and
  `DCAG.Cohomology.PerfectComplexes.isPerfect_iff_ringedSpace`: the two perfectness
  predicates agree.
* `AlgebraicGeometry.PerfectApproximation.approximationByPerfectComplexes_iff`: the two
  definitions of approximation by perfect complexes on a scheme agree.

## References

* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 08EM](https://stacks.math.columbia.edu/tag/08EM)
* [Stacks Project, Tag 08EN](https://stacks.math.columbia.edu/tag/08EN)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace DCAG.Cohomology.PerfectComplexes

universe u d

/-- The two spellings of perfectness of an object of the derived category of `𝒪_X`-modules
agree at coinciding space, ring and module universes. -/
theorem isPerfect_iff_ringedSpace {X : RingedSpace.{u, u}}
    [HasDerivedCategory.{d} (OXMod.{u, u, u} X)]
    (K : DerivedCategory (OXMod.{u, u, u} X)) :
    IsPerfect K ↔ RingedSpace.IsPerfect K :=
  Iff.rfl

end DCAG.Cohomology.PerfectComplexes

namespace AlgebraicGeometry.PerfectApproximation

universe u

attribute [local instance] HasDerivedCategory.standard

/-- `ApproximationByPerfectComplexes` and `HasApproximationByPerfectComplexes` agree on a
scheme. -/
theorem approximationByPerfectComplexes_iff (X : Scheme.{u}) :
    ApproximationByPerfectComplexes X ↔ HasApproximationByPerfectComplexes X :=
  Iff.rfl

end AlgebraicGeometry.PerfectApproximation

end
