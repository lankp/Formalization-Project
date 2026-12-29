/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
public import Preliminaries.CohomologyOnSites.PseudoCoherent.TriangulatedSubcategory
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage

/-!
# The bounded coherent and the perfect complexes form triangulated subcategories

The full subcategories `D^b_coh(X)` and `Perf(X)` of `D(𝒪_X)` contain zero and are closed under
shifts and extensions.  Statements on them as triangulated categories, and on the Verdier quotients
of `D^b_coh(X)`, use these instances.  They are properties, so their proofs do not enter the
meaning of the statements.

## Main definitions

* `DCAG.AlgebraicSpace.isTriangulated_dbCoh`: `D^b_coh(X)` is a triangulated subcategory.
* `DCAG.AlgebraicSpace.isTriangulated_perf`: `Perf(X)` is a triangulated subcategory.

## References

* [Stacks] The Stacks Project, Tags 06UQ, 08FT, 08FV and 08G9.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`D^b_coh(X)` is a triangulated subcategory of `D(𝒪_X)`**: it is the intersection of
`D^b_qc(X)` and the pseudo-coherent objects, which are triangulated subcategories (Stacks, Tags
06UQ and 08FV: AxiomMath's `isTriangulated_derivedCategoryBBounded` and
`RingedSite.isPseudoCoherentObject_isTriangulated`). -/
instance isTriangulated_dbCoh (Z : AlgebraicSpaces B S hS) : (DbCoh Z).IsTriangulated :=
  inferInstanceAs (DerivedCategoryB.derivedCategoryBBounded (qcoh Z) ⊓
    (smallEtaleRingedSite B S hS Z.1 Z.2).isPseudoCoherentObject).IsTriangulated

/-- **`Perf(X)` is a triangulated subcategory of `D(𝒪_X)`** (Stacks, Tag 08G9: AxiomMath's
`AlgebraicGeometry.Space.perfectProperty_isTriangulated`). -/
instance isTriangulated_perf (X : AlgebraicSpaces B S hS) : (Perf X).IsTriangulated :=
  perfectProperty_isTriangulated X

end DCAG.AlgebraicSpace
