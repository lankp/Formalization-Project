/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/TorsionComplete/Complete.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Mathlib
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.MoreOnAlgebra.DerivedComplete.AdicKoszulCompletion.Construction
public import Preliminaries.MoreOnAlgebra.DerivedComplete.AdicKoszulCompletion.LiftReflection
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion

/-!
# Derived complete objects as a triangulated subcategory

Let `I` be an ideal of a commutative ring `A`. An object of `D(A)` is derived `I`-complete when
the derived limit of the tower `⋯ → K → K` given by multiplication by `a` vanishes for every
`a ∈ I`. This file packages those objects as an `ObjectProperty` of `D(A)` and shows that the
property is triangulated: it contains zero, is closed under isomorphism and shift, and is stable
under extensions. It also shows that a map from an object on which some `a ∈ I` acts invertibly
into a derived `I`-complete object is zero, and that any reflection of `D(A)` onto the derived
`I`-complete objects annihilates such an object.

The module universe is independent of the ring universe throughout. Countable products exist in
`D(A)` because countable products of modules are exact, so the statements are unconditional.

## References

* [Stacks Project, Tag 091S](https://stacks.math.columbia.edu/tag/091S)
* [Stacks Project, Tag 0A6W](https://stacks.math.columbia.edu/tag/0A6W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe u v

namespace Dualizing

section Property

attribute [local instance] HasDerivedCategory.standard

variable (A : Type u) [CommRing A] (I : Ideal A)

/-- Countable products exist in `D(A)`, because countable products of `A`-modules are exact. -/
theorem hasProductsOfShape_nat_derivedCategory :
    HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{v} A)) :=
  DCAG.DerivedProducts.hasProductsOfShape_derivedCategory

end Property

end Dualizing

end
