/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/ZeroDimensionalAgreement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.ResolutionPostnikov

/-!
# The terms of a resolution of the diagonal

## Main results

* `AlgebraicGeometry.DiagonalResolution.isPerfect_origTerm`: the derived external products of a
  resolution of the diagonal are perfect.

## References

* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
* [Stacks Project, Tag 0G0B](https://stacks.math.columbia.edu/tag/0G0B)
* [Stacks Project, Tag 0FZ9](https://stacks.math.columbia.edu/tag/0FZ9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [Smooth A.hom] [IsProper A.hom]
  (R : DiagonalResolution A.hom)

namespace DiagonalResolution

omit [Smooth A.hom] [IsProper A.hom] in
/-- The terms of (0G09) are perfect. -/
theorem isPerfect_origTerm (n : ℕ) : IsPerfect (X := (pullback A.hom A.hom).toRingedSpace)
    (R.origTerm n) :=
  isPerfect_derivedTensor _ _
    (RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback.{u} _ _
      (isPerfect_singleFunctor_of_isFiniteLocallyFree A.left (R.left n)
        (R.left_finiteLocallyFree n)))
    (RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback.{u} _ _
      (R.isPerfect_single_right n))

end DiagonalResolution

end AlgebraicGeometry
