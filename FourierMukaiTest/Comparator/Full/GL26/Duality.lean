/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Duality.ClosedImage
import FourierMukai.Duality.FlatBoundedBaseChange
import FourierMukai.Duality.FlatPerfectBaseChange
import FourierMukai.Duality.Nagata
import FourierMukai.Duality.ProperShriek
import FourierMukai.Duality.RhoComposite
import FourierMukai.Duality.RhoProper
import FourierMukai.Duality.Sigma
import FourierMukai.Duality.TorLocus.RhoFiniteTorDimension
import FourierMukai.Duality.TorLocus.ShriekFiniteTorDimension
import FourierMukai.Duality.TorLocus.SigmaFiniteTorDimension
import FourierMukai.RelativelyPerfect.FiniteTorDimensionComparison

/-!
# The solution of the third-tier comparator for [GL26]: duality

The statements of `Preprints/Full/GL26.lean` on the functors `f^×` and `f^!`, proved from the
library's tagged theorems.
-/

namespace GL26

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open FourierMukai.AlgebraicSpace FourierMukai.Duality FourierMukai.RelativelyPerfect
open FourierMukai.Duality (RhoData)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

/-- **Lemma 2.21**, by `FourierMukai.Duality.isIso_rho_app_of_hasFiniteTorDimension`,
`isIso_rho_app_of_isProper`, `isIso_rho_app_of_isProper_comp` and `isIso_rho_app_of_dplusQc`. -/
theorem lem_neeman186 {X Y Z : AlgebraicSpaces B S hS} (f : Z ⟶ Y) (g : Y ⟶ X)
    (hZN : IsNoetherianSpace hZ Z) (hYN : IsNoetherianSpace hZ Y) (hXN : IsNoetherianSpace hZ X)
    (hfs : IsSeparated B S hS f.hom) (hf : IsFinitePresentation B S hS f.hom)
    (hgs : IsSeparated B S hS g.hom) (hg : IsFinitePresentation B S hS g.hom) :
    Nonempty (RhoData f g) ∧ ∀ D : RhoData f g,
      ∃ hi : IsQcqsHom hZ D.i,
        (∃! e : upperTimes D.i hi ≅ pullQc D.i, ∀ G,
          (pullPushAdj D.i).counit.app ((upperTimes D.i hi).obj G).obj ≫ (e.hom.app G).hom =
            (pull D.i).map ((upperTimesAdj D.i hi).counit.app G).hom) ∧
        ∀ e : upperTimes D.i hi ≅ pullQc D.i,
          (∀ G, (pullPushAdj D.i).counit.app ((upperTimes D.i hi).obj G).obj ≫ (e.hom.app G).hom =
            (pull D.i).map ((upperTimesAdj D.i hi).counit.app G).hom) →
          (HasGlobalFiniteTorDimension f → IsIso (rhoOfIso D hXN hYN hi e)) ∧
            (IsProperHom g → IsIso (rhoOfIso D hXN hYN hi e)) ∧
            (IsProperHom (f ≫ g) → IsIso (rhoOfIso D hXN hYN hi e)) ∧
            ∀ E, DplusQc X E.obj → IsIso ((rhoOfIso D hXN hYN hi e).app E) := by
  have hf' : IsNoethSepFpHom hZ f := ⟨hZN, hYN, hfs, hf⟩
  refine ⟨FourierMukai.Duality.nonempty_rhoData_of_isNoethSepFpHom hZ hf' ⟨hYN, hXN, hgs, hg⟩,
    fun D ↦ ?_⟩
  have hF := D.facts hXN hYN
  have hi := FourierMukai.Duality.isQcqsHom_of_qcqs hZ D.i hF.1.1 hF.1.2.1 hF.2.2.2.1.2.1
  refine ⟨hi, ⟨upperTimesIsoPullQc D.i hi hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2,
    counit_app_comp_upperTimesIsoPullQc_hom_app D.i hi _ _,
    eq_upperTimesIsoPullQc D.i hi _ _⟩, fun e he ↦ ?_⟩
  obtain rfl := eq_upperTimesIsoPullQc D.i hi hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2 e he
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
    FourierMukai.Duality.isIso_rho_app_of_dplusQc D hXN hYN⟩
  · have := FourierMukai.Duality.isIso_rho_app_of_hasFiniteTorDimension D hXN hYN
      (h.hasFiniteTorDimension hZ hYN.1 hYN.2.1 hZN.1 hZN.2.1)
    exact NatIso.isIso_of_isIso_app (FourierMukai.Duality.rho D hXN hYN)
  · have := FourierMukai.Duality.isIso_rho_app_of_isProper D hXN hYN h
    exact NatIso.isIso_of_isIso_app (FourierMukai.Duality.rho D hXN hYN)
  · have := FourierMukai.Duality.isIso_rho_app_of_isProper_comp D hXN hYN h
    exact NatIso.isIso_of_isIso_app (FourierMukai.Duality.rho D hXN hYN)

/-- **Lemma 2.22**, by `FourierMukai.Duality.upperTimesIsoUpperShriek`. -/
theorem lem_neeman187 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (hX : IsNoetherianSpace hZ X) (hfp : IsProperHom f)
    (c : FourierMukai.Duality.Compactification f) :
    Nonempty (upperTimes f hf ≅ upperShriek c hX.1 hX.2.1) :=
  ⟨upperTimesIsoUpperShriek hf hfp c hX.1⟩

/-- **Lemma 2.23**, by
`FourierMukai.Duality.isIso_shriekBaseChange_app_of_isFlat_of_hasFiniteTorDimension`,
`isIso_shriekBaseChange_app_of_isFlat`,
`isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension` and
`isIso_upperTimesBaseChange_app_of_isFlat`. -/
theorem lem_neeman188 {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z}
    {v : Y ⟶ Z} (sq : IsPullback u f g v) (hWN : IsNoetherianSpace hZ W)
    (hXN : IsNoetherianSpace hZ X) (hYN : IsNoetherianSpace hZ Y) (hZN : IsNoetherianSpace hZ Z)
    (hv : IsFlatHom v) :
    (IsFlatHom u →
      IsSeparated B S hS u.hom → IsFinitePresentation B S hS u.hom →
      IsSeparated B S hS f.hom → IsFinitePresentation B S hS f.hom →
      IsSeparated B S hS g.hom → IsFinitePresentation B S hS g.hom →
      IsSeparated B S hS v.hom → IsFinitePresentation B S hS v.hom →
      ∀ c : FourierMukai.Duality.Compactification g,
        (HasGlobalFiniteTorDimension f → IsIso (shriekBaseChange sq c hZN hYN hv)) ∧
          ∀ E, DplusQc Z E.obj → IsIso ((shriekBaseChange sq c hZN hYN hv).app E)) ∧
      (IsProperHom g → ∀ hg : IsQcqsHom hZ g,
        (HasGlobalFiniteTorDimension f → IsIso (upperTimesBaseChange sq hg hYN.1 hYN.2.1 hv)) ∧
          ∀ E, DplusQc Z E.obj → IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hv).app E)) := by
  refine ⟨fun hu hus hufp hfs hffp hgs hgfp hvs hvfp c ↦ ⟨fun h ↦ ?_,
    FourierMukai.Duality.isIso_shriekBaseChange_app_of_isFlat hZ sq c hZN hYN hv⟩,
    fun hgp hg ↦
    ⟨fun h ↦ ?_, FourierMukai.Duality.isIso_upperTimesBaseChange_app_of_isFlat hZ sq hg hgp hXN
      hZN hYN hv⟩⟩
  · have := FourierMukai.Duality.isIso_shriekBaseChange_app_of_isFlat_of_hasFiniteTorDimension
      sq c hZN hYN hv (h.hasFiniteTorDimension hZ hYN.1 hYN.2.1 hWN.1 hWN.2.1)
    exact NatIso.isIso_of_isIso_app _
  · have := FourierMukai.Duality.isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension
      hZ sq hg hgp hXN hZN hYN hv
      (h.hasFiniteTorDimension hZ hYN.1 hYN.2.1 hWN.1 hWN.2.1)
    exact NatIso.isIso_of_isIso_app _

/-- **Lemma 2.24**, by `FourierMukai.Duality.isIso_chi_of_perf`, `isIso_sigma_of_perf`
and `isIso_sigma_of_hasFiniteTorDimension`. -/
theorem lem_neeman189 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f) :
    (∀ E G, Perf X E.obj → IsIso ((chiNat f hf).app (E, G))) ∧
      ((hYN : IsNoetherianSpace hZ Y) → (hXN : IsNoetherianSpace hZ X) →
        IsSeparated B S hS f.hom → IsFinitePresentation B S hS f.hom →
          ∀ c : FourierMukai.Duality.Compactification f,
          (∀ E G, Perf X E.obj → IsIso ((sigmaNat c hXN.1 hXN.2.1).app (E, G))) ∧
            (HasGlobalFiniteTorDimension f → IsIso (sigmaNat c hXN.1 hXN.2.1))) := by
  refine ⟨fun E G hE ↦ FourierMukai.Duality.isIso_chi_of_perf f hf E G hE,
    fun hYN hXN hs hfp c ↦
      ⟨fun E G hE ↦ FourierMukai.Duality.isIso_sigma_of_perf c hXN.1 hXN.2.1 E G hE, fun h ↦ ?_⟩⟩
  have hf' : IsNoethSepFpHom hZ f := ⟨hYN, hXN, hs, hfp⟩
  obtain rfl : hXN = hf'.noetherian_target := rfl
  have (P : (Dqc X).FullSubcategory × (Dqc X).FullSubcategory) :
      IsIso ((sigmaNat c hf'.noetherian_target.1 hf'.noetherian_target.2.1).app P) := by
    obtain ⟨E, G⟩ := P
    exact FourierMukai.Duality.isIso_sigma_of_hasFiniteTorDimension hf'
      (h.hasFiniteTorDimension hZ hf'.noetherian_target.1 hf'.noetherian_target.2.1 hYN.1 hYN.2.1)
      c E G
  exact NatIso.isIso_of_isIso_app _

end

end GL26
