/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.AlgebraicSpace.HomVanishing
import FourierMukai.WeakApproximability.AlgebraicSpace.OpenPushforward
import FourierMukai.Mates.TorIndependentOfFlat
import FourierMukai.WeakApproximability.AlgebraicSpace.StandardWA

/-!
# Triangulated subcategories of the derived category of a represented space

## Main results

* `isTriangulated_qcohDerived_represented`, `isTriangulated_support_represented`: for the algebraic
  space represented by an object of the big fppf site, `D_qc` and the complexes supported on a
  closed subset are triangulated subcategories of the derived category.

The hypotheses of [LP26, Lemmas 5.5, 5.6 and 5.7] are satisfied by the statements of
`FourierMukaiExamples/WeakApproximability/Vanishing.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.WeakApproximability

open FourierMukai.AlgebraicSpace

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

attribute [local instance] isTriangulated_qcohDerived isTriangulated_support

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! The instances `isTriangulated_qcohDerived` and `isTriangulated_support` at the space of an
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
  isTriangulated_support _ T

end FourierMukai.WeakApproximability
