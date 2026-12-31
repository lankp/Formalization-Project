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
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.BetaBaseChangeMap
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.UpperShriekBaseChange

/-!
# Base change of the right adjoint of the pushforward: the square of identities

Over an affine, locally Noetherian base the square of identities is a fibered square of Noetherian
spaces along a proper flat morphism of finite presentation, and the base change morphism of the
right adjoint of the derived pushforward is an isomorphism there ([GL26, Lemma 9.1]), in both of its
forms.

## Main results

* `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_nonVacuity`:
  non-vacuity of Lemma 9.1 (`lem:base_change_relative_formula`): over an affine, locally
  Noetherian base `S`, the square of identities of `h_S` has `h_S` Noetherian and `f = 𝟙` proper,
  flat and of finite presentation, so it satisfies every hypothesis of
  `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper`, whose conclusion holds at
  every `E ∈ D_qc(h_S)`.
* `DCAG.Examples.isIso_upperTimesBeta_app_of_isProper_nonVacuity`: non-vacuity of
  `isIso_upperTimesBeta_app_of_isProper` and of
  `upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap`.

## References

* [GL26] Lemma 9.1.
-/

public section

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.BaseChange

section UpperShriekBaseChange

open DCAG.AlgebraicSpace DCAG.Duality DCAG.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- **Non-vacuity of Lemma 9.1** (`lem:base_change_relative_formula`): over an affine, locally
Noetherian base `S`, the square of identities of `h_S` has `h_S` Noetherian and `f = 𝟙` proper, flat
and of finite presentation, so it satisfies every hypothesis of
`isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper`, whose conclusion holds at
every `E ∈ D_qc(h_S)`. -/
theorem isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_nonVacuity [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS))
      (𝟙 (AlgebraicSpace.baseSpace B S hS))
        (𝟙 (AlgebraicSpace.baseSpace B S hS)))
          (hN : IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1)
      (hf : IsProper B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        _).hom)
      (hfl : IsFlat B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        _).hom)
      (_ : IsFinitePresentation B S hS
        (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶ _).hom),
      ∀ E, IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap sq
        (isNoetherianSpace_of_isProperHom _ hN hf).1
        (isNoetherianSpace_of_isProperHom _ hN hf).2.1
        hN.2.1 hN.1 hN.2.1 (torIndependent_of_isFlat_left _ _ hfl)).app E) := by
  have hN := isNoetherianSpace_baseSpace B S hS
  have hq := (isNoethSepFpHom_id hN).isQcqsHom
  have hp : IsProper B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
    _).hom :=
    isProperHom_id _
  have hfl : IsFlat B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
    _).hom :=
    isFlat_id B S hS (AlgebraicSpace.baseSpace B S hS).2
  have hfp : IsFinitePresentation B S hS
    (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶ _).hom :=
    ⟨isLocallyOfFinitePresentation_id B S hS (AlgebraicSpace.baseSpace B S hS).2, hq.qc, hq.qs⟩
  exact ⟨IsPullback.of_id_fst, hN, hp, hfl, hfp, fun E ↦
    isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper IsPullback.of_id_fst hN
        hN hp hfl hfp E⟩

end UpperShriekBaseChange

section BetaBaseChangeMap

open DCAG.AlgebraicSpace DCAG.IntegralTransform DCAG.Mates

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- **Non-vacuity** of `isIso_upperTimesBeta_app_of_isProper` and of
`upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap`: over an affine, locally
Noetherian base scheme `S`, the base space is a Noetherian object `X` of `Sp`, `𝟙 X` is proper,
flat and of finite presentation, the identity square is fibered and Tor independent with
invertible `θ`, and the conclusion of `isIso_upperTimesBeta_app_of_isProper` holds at
every `E`. -/
theorem isIso_upperTimesBeta_app_of_isProper_nonVacuity [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (X : Sp B S hS) (sq : IsPullback (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom
        (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom)
      (hθ : IsIso (dqcPullPushData.theta
        (commSq_of_isPullback sq))),
      IsNoetherian B S hS X.obj.1 ∧ IsProper B S hS (𝟙 X : X ⟶ X).hom.hom ∧
      IsFlat B S hS (𝟙 X : X ⟶ X).hom.hom ∧ IsFinitePresentation B S hS (𝟙 X : X ⟶ X).hom.hom ∧
      TorIndependent X.obj.2 X.obj.2 X.obj.2 (𝟙 X : X ⟶ X).hom.hom (𝟙 X : X ⟶ X).hom.hom ∧
      ∀ E : (AlgebraicSpace.Dqc X.obj).FullSubcategory,
        IsIso ((upperTimesBeta sq hθ).app
          E) := by
  obtain ⟨-, hN, hp, hfl, hfp, -⟩ :=
      isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_nonVacuity B S hS
  let X : Sp B S hS := ⟨AlgebraicSpace.baseSpace B S hS, hN.1, hN.2.1⟩
  have sq : IsPullback (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom
      (𝟙 X : X ⟶ X).hom := IsPullback.of_id_fst
  have hTor : TorIndependent X.obj.2 X.obj.2 X.obj.2 (𝟙 X : X ⟶ X).hom.hom
      (𝟙 X : X ⟶ X).hom.hom := torIndependent_of_isFlat_left (𝟙 X : X ⟶ X).hom _ hfl
  have hθ := isIso_theta_of_torIndep sq (torIndep_iff.2 hTor)
  exact ⟨X, sq, hθ, hN, hp, hfl, hfp, hTor, fun E ↦
    isIso_upperTimesBeta_app_of_isProper sq hN hN hp hfl hfp hθ E⟩

end BetaBaseChangeMap

end DCAG.Examples
