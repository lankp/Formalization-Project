/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherence.EtaleLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.NonVacuity
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.Coherence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity

/-!
# Non-vacuity of
`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Coherence/`

For
`AlgebraicSpace/DerivedCategoriesOfSpaces/Coherence/EtaleLocal.lean` (Stacks
07UB for `D^+_coh`, `D^b_coh`; used for GL26 Lemma 5.15, `lem:upper_shriek_coherent_cohomology`).

## Main results

* `dplusCoh_of_isZero`, `derivedCategoryBBounded_coh_of_isZero`: the zero object lies in
  `D^+_coh(X)` and `D^b_coh(X)` for every algebraic space `X` (the zero module is coherent,
  `DCAG.SheafOfModules.isCoherentOnSite_zero`).
* `hasEtaleLocalProperty_baseSpace`: over a locally Noetherian affine base scheme the base
  space is locally Noetherian, the hypothesis on `V` and `Y` in `EtaleLocal.lean`.
* `coherence_etaleLocal_nonVacuity`: the three statements together.
* Flat morphisms and étale scheme charts surjective on points exist: the identity is étale, and
  every quasi-compact algebraic space has an affine étale chart surjective on points
  (Stacks 03H6, `RelativelyPerfect.exists_affine_etale_chart`).

## References

* [GL26] Lemma 5.15.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 03H6.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The zero object lies in `D^b_coh(X)`. -/
theorem derivedCategoryBBounded_coh_of_isZero {X : AlgebraicSpaces B S hS}
    {E : D B S hS X} (hE : IsZero E) : DerivedCategoryB.derivedCategoryBBounded (coh X) E :=
  ⟨DerivedCategoryB.isBounded_of_isZero hE, fun n ↦
    ⟨dqc_of_isZero hE n, DCAG.SheafOfModules.isCoherentOnSite_zero (isZero_homology_of_isZero hE
      n)⟩⟩

/-- The zero object lies in `D^+_coh(X)`. -/
theorem dplusCoh_of_isZero {X : AlgebraicSpaces B S hS}
    {E : D B S hS X} (hE : IsZero E) : DplusCoh X E :=
  ⟨(derivedCategoryBBounded_coh_of_isZero hE).1.1, (derivedCategoryBBounded_coh_of_isZero hE).2⟩

/-- Over a locally Noetherian affine base scheme, the base space is locally Noetherian. -/
theorem hasEtaleLocalProperty_baseSpace
    [IsAffine S] [IsLocallyNoetherian S] :
    HasEtaleLocalProperty B S hS (baseSpace B S hS).1
      (fun W : Scheme.{u} ↦ IsLocallyNoetherian W) :=
  (isNoetherianSpace_baseSpace B S hS).2.2

section NonVacuity

open ZeroObject in
/-- **Non-vacuity**: over an affine locally Noetherian base scheme `S`, the base space is locally
Noetherian, and `0` lies in `D^b_coh` and `D^+_coh` of every algebraic space. -/
theorem coherence_etaleLocal_nonVacuity [IsAffine S]
    [IsLocallyNoetherian S] (X : AlgebraicSpaces B S hS) :
    HasEtaleLocalProperty B S hS (baseSpace B S hS).1
        (fun W : Scheme.{u} ↦ IsLocallyNoetherian W) ∧
      (DerivedCategoryB.derivedCategoryBBounded (coh X) : ObjectProperty (D B S hS X)) 0 ∧
        DplusCoh X 0 :=
  ⟨hasEtaleLocalProperty_baseSpace,
    derivedCategoryBBounded_coh_of_isZero (isZero_zero _),
    dplusCoh_of_isZero (isZero_zero _)⟩

end NonVacuity

end DCAG.Examples
