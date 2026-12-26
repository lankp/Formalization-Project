/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.Adjoints.BetaBaseChangeMap
import FourierMukai.BaseChange.Adjoints.UpperShriekBaseChange

/-!
# Base change of the right adjoint of the pushforward: the square of identities

Over an affine, locally Noetherian base the square of identities satisfies the hypotheses of
[GL26, Lemma 9.1], and the base change morphism of the right adjoint of the derived pushforward is
an isomorphism there, in both of its forms.
-/

universe u

namespace FourierMukai.Examples

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.BaseChange

section UpperShriekBaseChange

open FourierMukai.AlgebraicSpace FourierMukai.Duality FourierMukai.IntegralTransform

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (hZ : B.Contains (⊤_ Scheme.{u}))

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
          (hN : IsNoetherian B S hS hZ (AlgebraicSpace.baseSpace B S hS).1)
      (hf : IsProper B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        _).hom)
      (hfl : IsFlat B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        _).hom)
      (_ : IsFinitePresentation B S hS
        (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶ _).hom),
      ∀ E, IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap hZ sq
        (isNoetherian_of_isProper' hZ _ hN hf).1 (isNoetherian_of_isProper' hZ _ hN hf).2.1
        hN.2.1 hN.1 hN.2.1 (torIndependent_of_isFlat_left _ _ hfl)).app E) := by
  have hN := isNoetherianSpace_baseSpace B S hS hZ
  have hq := (isNoethSepFpHom_id hZ hN).isQcqsHom
  have hp : IsProper B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
    _).hom :=
    isProperHom_id _
  have hfl : IsFlat B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
    _).hom :=
    isFlat_id B S hS (AlgebraicSpace.baseSpace B S hS).2
  have hfp : IsFinitePresentation B S hS
    (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶ _).hom :=
    ⟨isLocallyOfFinitePresentation_id B S hS (AlgebraicSpace.baseSpace B S hS).2, hq.qc, hq.qs⟩
  exact ⟨IsPullback.of_id_fst, hN, hp, hfl, hfp, fun E =>
    isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper hZ IsPullback.of_id_fst hN
        hN hp hfl hfp E⟩

end UpperShriekBaseChange

section BetaBaseChangeMap

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.Mates

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

variable (B S hS) in
/-- **Non-vacuity** of `isIso_upperTimesBeta_app_of_isProper` and of
`upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap`: over an affine, locally
Noetherian base scheme `S`, the base space is a Noetherian object `X` of `Sp`, `𝟙 X` is proper,
flat and of finite presentation, the identity square is fibered and Tor independent with
invertible `θ`, and the conclusion of `isIso_upperTimesBeta_app_of_isProper` holds at
every `E`. -/
theorem isIso_upperTimesBeta_app_of_isProper_nonVacuity (hZ : B.Contains (⊤_
    Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (X : Sp B S hS hZ) (sq : IsPullback (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom
        (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom)
      (hθ : IsIso ((dqcPullPushData hZ).theta
        (commSq_of_isPullback sq))),
      IsNoetherian B S hS hZ X.obj.1 ∧ IsProper B S hS (𝟙 X : X ⟶ X).hom.hom ∧
      IsFlat B S hS (𝟙 X : X ⟶ X).hom.hom ∧ IsFinitePresentation B S hS (𝟙 X : X ⟶ X).hom.hom ∧
      TorIndependent X.obj.2 X.obj.2 X.obj.2 (𝟙 X : X ⟶ X).hom.hom (𝟙 X : X ⟶ X).hom.hom ∧
      ∀ E : (AlgebraicSpace.Dqc X.obj).FullSubcategory,
        IsIso ((upperTimesBeta sq hθ).app
          E) := by
  obtain ⟨-, hN, hp, hfl, hfp, -⟩ :=
      isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_nonVacuity B S hS hZ
  let X : Sp B S hS hZ := ⟨AlgebraicSpace.baseSpace B S hS, hN.1, hN.2.1⟩
  have sq : IsPullback (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom
      (𝟙 X : X ⟶ X).hom := IsPullback.of_id_fst
  have hTor : TorIndependent X.obj.2 X.obj.2 X.obj.2 (𝟙 X : X ⟶ X).hom.hom
      (𝟙 X : X ⟶ X).hom.hom := torIndependent_of_isFlat_left (𝟙 X : X ⟶ X).hom _ hfl
  have hθ := isIso_theta_of_torIndep sq hTor
  exact ⟨X, sq, hθ, hN, hp, hfl, hfp, hTor, fun E =>
    isIso_upperTimesBeta_app_of_isProper sq hN hN hp hfl hfp hθ E⟩

end BetaBaseChangeMap

end FourierMukai.Examples
