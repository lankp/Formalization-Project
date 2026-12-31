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
import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.RelativeDual
import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.UpperTimes
import TopicsForDerivedCategoriesInGeometry.Duality.NonVacuity
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.AlgebraicSpace.InternalHom
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity

/-!
# Non-vacuity of GL26 Lemma 9.2 and Propositions 9.3, 9.6 over algebraic spaces

The hypotheses of `isIso_relativeDualBaseChange`
(`BaseChange/Adjoints/RelativeDualizingBaseChange.lean`; GL26 Lemma 9.2,
`lem:base_change_relative_dualizing_complex`) and of Propositions 9.3 and 9.6 are satisfiable.

## Main results

* `isIso_relativeDualBaseChange_nonVacuity`: the hypotheses of `isIso_relativeDualBaseChange` and
  of Propositions 9.3 and 9.6 (`AdjointKernel.lean`) on the identity square of the base space:
  Noetherian, `𝟙` proper, flat and quasi-affine, a coherator, and `E = 0` in `D^b_coh`,
  relatively perfect, quasi-perfect and pseudo-coherent.  (The invertibility `hθ` of the
  `^*`-`_*` base change map holds for every square with a flat side, Stacks 08IR,
  `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`.)

## References

* [GL26] Lemma 9.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 08IR.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples

open DCAG.BaseChange

open DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace DCAG.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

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
    ⟨_, ⟨coheratorAdj _ hN.1 hN.2.1⟩⟩, DbCoh_of_isZero (Limits.isZero_zero _),
    isRelativelyPerfect_of_isZero _ (Limits.isZero_zero _),
    isQuasiPerfect_of_isZero _ (Limits.isZero_zero _),
    IsPseudoCoherent_of_isZero (Limits.isZero_zero _)⟩

end DCAG.Examples
