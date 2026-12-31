/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.TorIndependentOfFlat
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.HomVanishing
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.OpenPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.StandardWA

/-!
# Triangulated subcategories of the derived category of a represented space

The full subcategories to which the results on weak approximability apply are triangulated
subcategories.

## Main results

* `isTriangulated_qcohDerived_represented`, `isTriangulated_support_represented`: for the algebraic
  space represented by an object of the big fppf site, `D_qc` and the complexes supported on a
  closed subset are triangulated subcategories of the derived category.

The hypotheses of [LP26, Lemmas 5.5, 5.6 and 5.7] are satisfied by the statements of
`FourierMukaiTheory/Examples/WeakApproximability/Vanishing.lean`.

## References

* [LP26] Lemmas 5.5, 5.6 and 5.7.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.WeakApproximability

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

attribute [local instance] isTriangulated_qcohDerived

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! The instances `isTriangulated_qcohDerived` and
`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn` at the space of an
object of the site (instance search does not see through its reducible definition). -/

/-- `D_qc` of the space represented by an object of the site is a triangulated subcategory. -/
theorem isTriangulated_qcohDerived_represented (T₀ : BigFppfOver B S hS) :
    (QcohDerived B S hS (Space.representedSpace T₀)).IsTriangulated :=
  isTriangulated_qcohDerived _

/-- `D_T` of the space represented by an object of the site is a triangulated subcategory. -/
theorem isTriangulated_support_represented (T₀ : BigFppfOver B S hS)
    (T : Set (points B S hS (Space.representedSpace T₀).1)) :
    ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS
      (Space.representedSpace T₀).1 (Space.representedSpace T₀).2 T) :=
  isTriangulated_cohomologySupportedOn _ T

end DCAG.WeakApproximability
