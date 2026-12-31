/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/LocalCohomology/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.RightAdjoint

/-!
# Local cohomology with support in a closed subset

Let `I` be a finitely generated ideal of a commutative ring `A`, and `Z = V(I)`.  Local cohomology
with support in `Z` is the right adjoint `RΓ_Z` of the inclusion into `D(A)` of the full
subcategory of the objects with `I`-power torsion cohomology.

## Main definitions

* `Dualizing.localCohomologyFunctor`: the functor `RΓ_Z`.

## References

* [Stacks Project, Tag 0A6Q](https://stacks.math.columbia.edu/tag/0A6Q)
-/

@[expose] public noncomputable section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- Local cohomology with support in `V(I)`, as a functor from `D(A)` to the full subcategory of the
objects with `I`-power torsion cohomology ([Stacks, Tag 0A6Q]). -/
@[stacks 0A6Q "the functor"]
def localCohomologyFunctor
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    DerivedCategory (ModuleCat.{v} A) ⥤
      PowerTorsionDerivedCategory A I hI :=
  (localCohomologyRightAdjoint A I hI).1

end Dualizing
