/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/LongExactSequence/Triangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.MoreOnAlgebra.ExtendMap
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.IPowerTorsion.Resolution
public import SchemeTheory.LocalCohomology.LowDegree
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence

/-!
# The subcategory of objects with power torsion cohomology is triangulated

Let `I` be a finitely generated ideal of a commutative ring `A`.  The objects of `D(A)` with
`I`-power torsion cohomology form a triangulated subcategory, closed under isomorphisms.

## Main results

* `DCAG.LocalCohomology.derivedPowerTorsionProperty_isClosedUnderIsomorphisms`
* `DCAG.LocalCohomology.derivedPowerTorsionProperty_isTriangulated`

## References

* [Stacks Project, Tag 0A6R](https://stacks.math.columbia.edu/tag/0A6R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

attribute [local instance] HasDerivedCategory.standard

universe w u

namespace DCAG.LocalCohomology

/-- An object of `D(A)` isomorphic to one with `I`-power torsion cohomology has it too. -/
theorem derivedPowerTorsionProperty_isClosedUnderIsomorphisms
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    (Dualizing.derivedPowerTorsionProperty.{u, w} A I hI).IsClosedUnderIsomorphisms where
  of_iso e h i := (Dualizing.powerTorsionModuleProperty A I hI).prop_of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso e) (h i)

attribute [local instance] derivedPowerTorsionProperty_isClosedUnderIsomorphisms

/-- The objects with `I`-power torsion cohomology form a triangulated subcategory of `D(A)`. -/
theorem derivedPowerTorsionProperty_isTriangulated
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    (Dualizing.derivedPowerTorsionProperty.{u, w} A I hI).IsTriangulated := by
  let P := Dualizing.derivedPowerTorsionProperty.{u, w} A I hI
  let S := Dualizing.powerTorsionModuleProperty.{u, w} A I hI
  have : P.ContainsZero := ⟨⟨0, isZero_zero _, fun i ↦
    S.prop_of_isZero ((DerivedCategory.homologyFunctor _ i).map_isZero (isZero_zero _))⟩⟩
  have : P.IsStableUnderShift ℤ := ⟨fun n ↦ ⟨fun X h i ↦
    S.prop_of_iso (((DerivedCategory.homologyFunctor (ModuleCat.{w} A) 0).shiftIso
      n i (n + i) rfl).app X).symm (h (n + i))⟩⟩
  have : P.IsTriangulatedClosed₂ := .mk' (fun T hT h₁ h₃ i ↦
    S.prop_X₂_of_exact (DerivedCategory.HomologySequence.exact₂ T hT i) (h₁ i) (h₃ i))
  exact {}

end DCAG.LocalCohomology
