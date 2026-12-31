/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.LongExactSequence.Triangulated
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.MoreOnAlgebra.ExtendMap
public import SchemeTheory.LocalCohomology.LowDegree
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# `D_{V(I)}(A)` is a thick subcategory of `D(A)`

For a commutative ring `A` and a finitely generated ideal `I`, AxiomMath's
`Dualizing.derivedPowerTorsionProperty A I hI` is the full subcategory `D_{V(I)}(A)` of `D(A)` on
the complexes whose cohomology modules are `I`-power torsion (Stacks 0A6N).  AxiomMath proves
that it is closed under isomorphisms and triangulated
(`DCAG.LocalCohomology.derivedPowerTorsionProperty_isClosedUnderIsomorphisms` and
`DCAG.LocalCohomology.derivedPowerTorsionProperty_isTriangulated`) and uses these as local
instances.  This file makes them global instances, and adds that `D_{V(I)}(A)` is stable under
retracts, so that it is a thick subcategory.

The last fact comes from writing `D_{V(I)}(A)` as AxiomMath's `D_B(A)` for the Serre class `B`
of `I`-power-torsion modules (`Dualizing.powerTorsionModuleProperty_isSerreClass`), whose
stability under retracts is `DerivedCategoryB.derivedCategoryB_isStableUnderRetracts`.

## Main results

* `Dualizing.derivedPowerTorsionProperty_iff`: membership in `D_{V(I)}(A)` is `I`-power torsion
  of every cohomology module.
* `Dualizing.derivedPowerTorsionProperty_eq_derivedCategoryB`: `D_{V(I)}(A)` is `D_B(A)` for
  `B` the `I`-power-torsion modules.
* `Dualizing.instIsStableUnderRetractsDerivedPowerTorsionProperty`: `D_{V(I)}(A)` is stable under
  retracts.

## References

* [Stacks Project, Tag 0A6N](https://stacks.math.columbia.edu/tag/0A6N)
-/

@[expose] public section

open CategoryTheory

universe u v

attribute [instance] DCAG.LocalCohomology.derivedPowerTorsionProperty_isClosedUnderIsomorphisms
  DCAG.LocalCohomology.derivedPowerTorsionProperty_isTriangulated

namespace Dualizing

attribute [local instance] HasDerivedCategory.standard

variable (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG)

/-- `D_{V(I)}(A)` is `D_B(A)` for the Serre class `B` of `I`-power-torsion `A`-modules. -/
theorem derivedPowerTorsionProperty_eq_derivedCategoryB :
    derivedPowerTorsionProperty.{u, v} A I hI =
      DerivedCategoryB.derivedCategoryB (powerTorsionModuleProperty.{u, v} A I hI) :=
  rfl

/-- An object of `D(A)` lies in `D_{V(I)}(A)` iff each of its cohomology modules is `I`-power
torsion. -/
theorem derivedPowerTorsionProperty_iff (X : DerivedCategory (ModuleCat.{v} A)) :
    derivedPowerTorsionProperty.{u, v} A I hI X ↔
      ∀ i : ℤ, Module.IsIPowerTorsion A
        ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj X) I :=
  Iff.rfl

/-- `D_{V(I)}(A)` is stable under retracts. -/
instance instIsStableUnderRetractsDerivedPowerTorsionProperty :
    (derivedPowerTorsionProperty.{u, v} A I hI).IsStableUnderRetracts := by
  rw [derivedPowerTorsionProperty_eq_derivedCategoryB]
  exact DerivedCategoryB.derivedCategoryB_isStableUnderRetracts _
    (WeakSerre.isWeakSerre_of_isWeakSerreClass _)

end Dualizing
