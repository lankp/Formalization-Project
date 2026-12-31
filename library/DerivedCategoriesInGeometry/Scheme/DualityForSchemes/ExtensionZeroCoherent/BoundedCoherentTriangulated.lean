/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ExtensionZeroCoherent/BoundedCoherentTriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.HomologicalAlgebra.CoherentTwoOutOfThree.Basic
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# The triangulated category `D^b_{Coh}(𝒪_X)`

The objects of `D(𝒪_X)` with bounded and coherent cohomology form a triangulated subcategory, since
the coherent modules are a weak Serre class.  Hence `AlgebraicGeometry.BoundedCoherentDerived X` is
a pretriangulated category.

## Main results

* `AlgebraicGeometry.isTriangulated_boundedCoherentDerived`: `D^b_{Coh}(𝒪_X)` is a triangulated
  subcategory of `D(𝒪_X)`.

## Implementation notes

The derived category is the model `HasDerivedCategory.standard`.

## References

* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

/-- **The objects of `D(𝒪_X)` with bounded and coherent cohomology form a triangulated
subcategory.** See also [Stacks, Tag 01BY (5)]. -/
instance isTriangulated_boundedCoherentDerived (X : Scheme.{u}) :
    (boundedCoherentDerived X).IsTriangulated :=
  DerivedCategoryB.isTriangulated_derivedCategoryBBounded _

end AlgebraicGeometry

end
