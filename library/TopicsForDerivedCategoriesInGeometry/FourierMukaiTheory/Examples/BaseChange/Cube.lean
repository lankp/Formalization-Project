/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
import Preliminaries.Topology.Specialization.Lifting
import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
import Preliminaries.MoreOnAlgebra.FiniteTorDimension
import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
import Preliminaries.CohomologyOnSites.Slice.FlatLocality
import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Smooth
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.CubeIsomorphisms
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity

/-!
# The cube of a flat base change: the identity cube

The cube of identities of an algebraic space, with the zero kernel, satisfies the hypotheses under
which the base change morphism of the cube is an isomorphism.  For a Noetherian space it is an
example of the cube of [GL26, Setup 2.20].

## Main results

* `DCAG.Examples.isIso_beta_app_of_isFlat_nonVacuity`: non-vacuity of
  `isIso_beta_app_of_isFlat`.
* `DCAG.Examples.isFMCubeSetup_constFMCube`: the identity cube of a Noetherian space.

## References

* [GL26] Setup 2.20.
-/

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
  DCAG.BaseChange.FMCube
open DCAG.BaseChange

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of `isIso_beta_app_of_isFlat`**: the identity cube on any algebraic
space, with a zero kernel, satisfies all its hypotheses (identities are flat, quasi-compact and
quasi-separated: AxiomMath's `isFlat_id`, `isQuasiCompact_of_isIso`, `isQuasiSeparated_of_mono`). -/
theorem isIso_beta_app_of_isFlat_nonVacuity (X : AlgebraicSpaces B S hS) :
    IsFlat B S hS (constFMCube (AlgebraicSpaces B S hS) X).f'₂.hom ∧
      IsQuasiCompact B S hS (constFMCube (AlgebraicSpaces B S hS) X).t₁.hom ∧
      IsQuasiSeparated B S hS (constFMCube (AlgebraicSpaces B S hS) X).t₁.hom ∧
      IsQuasiCompact B S hS (constFMCube (AlgebraicSpaces B S hS) X).t'.hom ∧
      IsQuasiSeparated B S hS (constFMCube (AlgebraicSpaces B S hS) X).t'.hom ∧
      AlgebraicSpace.Dqc X (zeroObj X) :=
  ⟨isFlat_id B S hS X.2, isQuasiCompact_of_isIso B S hS (𝟙 X.1),
    isQuasiSeparated_of_mono B S hS (𝟙 X.1) inferInstance, isQuasiCompact_of_isIso B S hS (𝟙 X.1),
    isQuasiSeparated_of_mono B S hS (𝟙 X.1) inferInstance, AlgebraicSpace.Dqc_of_isZero
      (isZero_zeroObj X)⟩

/-- The cube of identities of a Noetherian algebraic space `X` satisfies the hypotheses of
[GL26, Setup 2.20] (`setup:fm_cube_pullback`): the identity of `X` is proper and flat. -/
theorem isFMCubeSetup_constFMCube {X : AlgebraicSpaces B S hS}
    (hX : AlgebraicSpace.IsNoetherianSpace X) :
    IsFMCubeSetup (constFMCube (AlgebraicSpaces B S hS) X) where
  isNoetherianSpace_T := hX
  isNoetherianSpace_S₀ := hX
  isProperHom_f₁ := AlgebraicSpace.isProperHom_id X
  isFlatHom_f₁ := AlgebraicSpace.isFlatHom_id X
  isProperHom_f₂ := AlgebraicSpace.isProperHom_id X
  isFlatHom_f₂ := AlgebraicSpace.isFlatHom_id X

end DCAG.Examples
