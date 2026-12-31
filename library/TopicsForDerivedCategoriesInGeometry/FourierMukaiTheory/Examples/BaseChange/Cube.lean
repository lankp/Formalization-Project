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
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Smooth
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.CubeIsomorphisms
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity

/-!
# The cube of a flat base change: the identity cube

The cube of identities of an algebraic space, with the zero kernel, satisfies the hypotheses under
which the base change morphism of the cube is an isomorphism.  For a Noetherian space it is an
example of the cube setup `IsFMCubeSetup` ([GL26, Setup 2.20]): `f₁`, `f₂` proper and flat, `S` and
`T` Noetherian.

## Main results

* `DCAG.Examples.isIso_beta_app_of_isFlat_nonVacuity`: non-vacuity of
  `isIso_beta_app_of_isFlat`.
* `DCAG.Examples.isFMCubeSetup_constFMCube`: the identity cube of a Noetherian space.

## References

* [GL26] Setup 2.20.
-/

public section

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
  DCAG.BaseChange.FMCube
open DCAG.BaseChange

attribute [local instance 10000] HasDerivedCategory.standard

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
    isQuasiSeparated_of_mono B S hS (𝟙 X.1) inferInstance, AlgebraicSpace.dqc_of_isZero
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
