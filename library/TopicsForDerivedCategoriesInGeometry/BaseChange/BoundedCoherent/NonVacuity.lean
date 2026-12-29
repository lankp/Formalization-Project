/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.BaseChangePseudoCoherent
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.Preservation
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.Reflecting
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.TrivialFibre
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity

/-!
# The support of a zero object

A zero object of the derived category of an algebraic space `X` has empty support, and lies in
`D^b_{coh,Z}(X)` for `Z = |X|`.

## Main results

* `supp_eq_empty_of_isZero`: the support of a zero object is empty
  (`AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero`).
* `dbCohSupported_of_isZero`: a zero object lies in `D^b_{coh,Z}(X)` for `Z = |X|`.

The hypotheses of the results of this folder are satisfied by the
statements of
`FourierMukaiTheory/Examples/BaseChange/BoundedCoherent.lean`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 04K5.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace DCAG.RelativelyPerfect

open DCAG.IntegralTransform DCAG.Openness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The support of a zero object is empty (Stacks 04K5,
`AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero`). -/
theorem supp_eq_empty_of_isZero
    {X : AlgebraicSpaces B S hS} {E : D B S hS X} (hE : IsZero E) : supp X E = ∅ :=
  Set.iUnion_eq_empty.2 fun j ↦ ((AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero B S
    hS) X _).2 (isZero_homology_of_isZero hE j)

/-- A zero object lies in `D^b_{coh,Z}(X)` for `Z = |X|`. -/
theorem dbCohSupported_of_isZero {X : AlgebraicSpaces B S hS} {E : D B S hS X} (hE : IsZero E) :
    DbCohSupported X Set.univ E :=
  ⟨DbCoh_of_isZero hE, Set.subset_univ _⟩

end DCAG.BaseChange
