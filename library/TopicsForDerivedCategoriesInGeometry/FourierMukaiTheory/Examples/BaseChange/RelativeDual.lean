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
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.RelativeDual
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.UpperTimes
public import TopicsForDerivedCategoriesInGeometry.Duality.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.AlgebraicSpace.InternalHom
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity

/-!
# Base change of relative duals and of adjoint kernels: the identity square

The hypotheses under which relative duals commute with quasi-affine base change
(`isIso_relativeDualBaseChange`, `BaseChange/Adjoints/RelativeDualizingBaseChange.lean`; GL26 Lemma
9.2, `lem:base_change_relative_dualizing_complex`), and with them the kernels of the adjoints of an
integral transform (GL26 Propositions 9.3 and 9.6), are satisfiable.

## Main results

* `isIso_relativeDualBaseChange_nonVacuity`: the hypotheses of `isIso_relativeDualBaseChange` and
  of Propositions 9.3 and 9.6 (`AdjointKernel.lean`) on the identity square of the base space:
  Noetherian, `𝟙` proper, flat and quasi-affine, a coherator, and `E = 0` in `D^b_coh`,
  relatively perfect, quasi-perfect and pseudo-coherent.  (The invertibility `hθ` of the
  `^*`-`_*` base change map holds for every square with a flat side,
  `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`.)

## References

* [GL26] Lemma 9.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 08IR.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples

open DCAG.BaseChange

open DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace DCAG.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 9.2 and Propositions 9.3, 9.6, non-vacuity**: over an affine,
locally Noetherian base scheme `S`, the identity of the base space is proper, flat and
quasi-affine between Noetherian objects of `Sp`, the base space has a coherator, and `E = 0` is
in `D^b_coh`, relatively perfect, quasi-perfect and pseudo-coherent. -/
theorem isIso_relativeDualBaseChange_nonVacuity
    [IsAffine S] [IsLocallyNoetherian S] :
    ∃ (X : Sp B S hS), IsNoetherian B S hS X.obj.1 ∧
      IsProper B S hS (𝟙 X : X ⟶ X).hom.hom ∧ IsFlat B S hS (𝟙 X : X ⟶ X).hom.hom ∧
      AlgebraicSpace.IsQuasiAffineHom (𝟙 X : X ⟶ X).hom ∧
      (∃ Q : D B S hS X.obj ⥤ (Dqc X.obj).FullSubcategory, Nonempty ((Dqc X.obj).ι ⊣ Q)) ∧
      DbCoh X.obj (zeroQc X.obj).obj ∧ RelativelyPerfect.IsRelativelyPerfect
        (𝟙 X : X ⟶ X).hom (zeroQc X.obj).obj ∧
      IsQuasiPerfect (𝟙 X : X ⟶ X).hom (zeroQc X.obj).obj ∧
      AlgebraicSpace.IsPseudoCoherent X.obj (zeroQc X.obj).obj := by
  have hN := isNoetherianSpace_baseSpace B S hS
  exact ⟨⟨AlgebraicSpace.baseSpace B S hS, hN.1, hN.2.1⟩, hN, isProperHom_id _,
    isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS _), isQuasiAffineHom_id _,
    ⟨_, ⟨coheratorAdj _ hN.1 hN.2.1⟩⟩, dbCoh_of_isZero (Limits.isZero_zero _),
    isRelativelyPerfect_of_isZero _ (Limits.isZero_zero _),
    isQuasiPerfect_of_isZero _ (Limits.isZero_zero _),
    isPseudoCoherent_of_isZero (Limits.isZero_zero _)⟩

end DCAG.Examples
