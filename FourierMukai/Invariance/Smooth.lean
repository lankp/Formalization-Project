/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Smooth
import FourierMukai.BaseChange.BoundedCoherent.NoetherianBaseChange
import FourierMukai.Equivalence.DescentAscent
import FourierMukai.Equivalence.Induced
import FourierMukai.Invariance.FourierMukaiKernel
import FourierMukai.Invariance.RelativelyPerfectFree
import FourierMukai.Openness.PartnersEquivalence
import FourierMukai.Perfectness.RegularCriterion

/-!
# Smoothness of Fourier–Mukai partners

Let `f₁ : Y₁ ⟶ S'` and `f₂ : Y₂ ⟶ S'` be proper flat morphisms of Noetherian algebraic spaces.  If
`Y₁` and `Y₂` are Fourier–Mukai `S'`-partners, then `f₁` is smooth if and only if `f₂` is smooth.

## Main results

* `FourierMukai.Invariance.isEquivalenceOn_fibreTransform`: along a quasi-affine base change
  `T ⟶ S'` from a Noetherian space, the transform of the base change of the kernel restricts to
  equivalences on `D_qc`, on `Dᵇ_coh` and on `Perf`.
* `FourierMukai.Invariance.isRegularSpace_pullback_of_isRegularSpace_pullback`: if
  `Y₁ ×_{S'} T` is regular, so is `Y₂ ×_{S'} T`.
* `FourierMukai.Invariance.isSmoothHom_iff_of_isFourierMukaiKernel`: the invariance of
  smoothness (`prop:smoothness`).

## References

* [GL26b, Proposition 5.7]
* [GL26, Remark 2.7, Corollary 6.18, Lemma 10.9, Remark 10.10 and Theorem 10.13]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries
  FourierMukai.RelativelyPerfect

namespace FourierMukai.Invariance

open FourierMukai.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- Let `F` restrict to an equivalence `P → Q` and map `P'` into `Q'`.  If `P ⊆ P'`, then
`Q ⊆ Q'`. -/
theorem le_of_isEquivalenceOn {C D : Type*} [Category* C] [Category* D] {P P' : ObjectProperty C}
    {Q Q' : ObjectProperty D} [Q'.IsClosedUnderIsomorphisms] {F : C ⥤ D}
    (hF : IsEquivalenceOn P Q F) (hF' : ∀ X, P' X → Q' (F.obj X)) (h : P ≤ P') : Q ≤ Q' := by
  obtain ⟨hPQ, _⟩ := hF
  intro A hA
  obtain ⟨X, ⟨e⟩⟩ := (inferInstance :
    (Q.lift (P.ι ⋙ F) fun X ↦ hPQ X.obj X.property).EssSurj).mem_essImage ⟨A, hA⟩
  exact Q'.prop_of_iso (Q.ι.mapIso e) (hF' _ (h _ X.property))

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- Let `f₁`, `f₂` be proper and flat over a Noetherian `S'` and let `E ∈ Dᵇ_coh(Y₁ ×_{S'} Y₂)`
define an equivalence `Φ_E`.  For every `t : T ⟶ S'` from a Noetherian algebraic space, the derived
pullback of `E` to `Y₁ ×_{S'} Y₂ ×_{S'} T` is relatively perfect over each `Y_i ×_{S'} T`
([GL26, Remark 2.7 and Corollary 6.18]); in particular it lies in `Dᵇ_coh`. -/
theorem isRelPerfOver_and_dbCoh_baseChangeKernel {hZ : B.Contains (⊤_ Scheme.{u})}
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (h : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E))
    (hT : IsNoetherianSpace hZ T) (t : T ⟶ S') :
    (IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
      (IntegralTransform.baseChangeKernel f₁ f₂ t E) ∧
      IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
        (IntegralTransform.baseChangeKernel f₁ f₂ t E)) ∧
      DbCoh _ (IntegralTransform.baseChangeKernel f₁ f₂ t E) := by
  have hY₁ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hW := BaseChange.isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ f₂) hY₂
    (BaseChange.isProperHom_snd hf₁)
  obtain ⟨h₁, h₂⟩ := isRelPerfOver_of_isEquivalenceOn hZ
    f₁ f₂ hS' hY₁ hY₂ hf₁ hf₂ E
    (BaseChange.dminusCoh_of_isPseudoCoherent hZ hW hE.1.2 hE.2) (.inr (.inr (.inl h)))
  obtain ⟨hc₁, hc₂⟩ :=
    BaseChange.isRelPerfOver_baseChangeKernel_of_isNoetherianSpace hZ
      f₁ f₂ t hS' hT hf₁ hf₂
  have hT₁ := hc₁ hfl₂ E hE.1.2 h₁
  exact ⟨⟨hT₁, hc₂ hfl₁ E hE.1.2 h₂⟩, RelativelyPerfect.dbqc_of_isRelativelyPerfect _ hT₁,
    isPseudoCoherent_smallEtaleDerivedModulePullback (cubeMap f₁ f₂ t) E hE.2⟩

/-- In the situation of `isRelPerfOver_and_dbCoh_baseChangeKernel`, if `t : T ⟶ S'` is quasi-affine,
then the transform of the derived pullback of `E` restricts to equivalences on `D_qc`, on `Dᵇ_coh`
and on `Perf` ([GL26, Lemma 10.9 and Theorem 10.13]). -/
theorem isEquivalenceOn_fibreTransform {hZ : B.Contains (⊤_ Scheme.{u})}
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (h : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E))
    (hT : IsNoetherianSpace hZ T) (t : T ⟶ S') (ht : AlgebraicSpace.IsQuasiAffineHom t) :
    IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t E) ∧
      IsEquivalenceOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ t E) ∧
        IsEquivalenceOn (Perf _) (Perf _) (IntegralTransform.fibreTransform f₁ f₂ t E) := by
  have hY₁ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hW := BaseChange.isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ f₂) hY₂
    (BaseChange.isProperHom_snd hf₁)
  obtain ⟨h₁, h₂⟩ := isRelPerfOver_of_isEquivalenceOn hZ
    f₁ f₂ hS' hY₁ hY₂ hf₁ hf₂ E
    (BaseChange.dminusCoh_of_isPseudoCoherent hZ hW hE.1.2 hE.2) (.inr (.inr (.inl h)))
  have hbT := ((Equivalence.tfae_descentAscent hZ f₁ f₂ hS' hf₁ hfl₁ hf₂
    hfl₂ E hE.1.2 hE.2 h₁ h₂ true).out 1 2).1 h
  replace hbT := hbT T t hT ht
  obtain ⟨⟨hT₁, hT₂⟩, hET⟩ :=
    isRelPerfOver_and_dbCoh_baseChangeKernel hS' hf₁ hfl₁ hf₂ hfl₂ hE h hT t
  have hp₁ : IsProperHom (pullback.snd f₁ t) := BaseChange.isProperHom_snd hf₁
  have hp₂ : IsProperHom (pullback.snd f₂ t) := BaseChange.isProperHom_snd hf₂
  have htfae := Equivalence.tfae_fFOrEquivOn_dqc_dbCoh_perf hZ _ _ hT
    (BaseChange.isNoetherianSpace_of_isProperHom hZ _ hT hp₁)
    (BaseChange.isNoetherianSpace_of_isProperHom hZ _ hT hp₂) hp₁ hp₂ _ hET hT₁ hT₂ true
  exact ⟨(htfae.out 1 2).2 hbT, hbT, (htfae.out 2 3).1 hbT⟩

/-- In the situation of `isEquivalenceOn_fibreTransform`, if `Y₁ ×_{S'} T` is regular, then so is
`Y₂ ×_{S'} T`: the equality `Perf = Dᵇ_coh` ([GL26b, Lemma 5.6]) passes from the first to the second
along the equivalences. -/
theorem isRegularSpace_pullback_of_isRegularSpace_pullback {hZ : B.Contains (⊤_ Scheme.{u})}
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (h : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E))
    (hT : IsNoetherianSpace hZ T) (t : T ⟶ S') (ht : AlgebraicSpace.IsQuasiAffineHom t)
    (hreg : IsRegularSpace (pullback f₁ t)) :
    IsRegularSpace (pullback f₂ t) := by
  obtain ⟨-, hb, hperf⟩ := isEquivalenceOn_fibreTransform hS' hf₁ hfl₁ hf₂ hfl₂ hE h hT t ht
  have h₁ := (Perfectness.isRegularSpace_iff_perf_eq_dbCoh
    (BaseChange.isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ t) hT
      (BaseChange.isProperHom_snd hf₁))).1 hreg
  exact Perfectness.isRegularSpace_of_dbCoh_le_perf
    (BaseChange.isNoetherianSpace_of_isProperHom hZ (pullback.snd f₂ t) hT
      (BaseChange.isProperHom_snd hf₂))
    (le_of_isEquivalenceOn hb hperf.1 h₁.ge)

/-- One direction of `isSmoothHom_iff_of_isFourierMukaiKernel`: if `f₁` is smooth, then `f₂` is
smooth. -/
theorem isSmoothHom_of_isFourierMukaiKernel {hZ : B.Contains (⊤_ Scheme.{u})}
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : IsFourierMukaiKernel f₁ f₂ E) (hsm : IsSmoothHom f₁) : IsSmoothHom f₂ := by
  have hfp : IsLocallyOfFinitePresentationHom f₂ :=
    (isFinitePresentation_of_isFiniteType B S hS Y₂.2 S'.2 f₂.hom hS'.2.2 hf₂.2.1
      (IntegralTransform.isQuasiSeparated_of_isProper hf₂)).1
  refine ((AlgebraicSpace.isSmoothHom_tfae f₂ hfp hfl₂).out 1 2).2 fun x ↦ ?_
  refine (AlgebraicSpace.isSmoothHom_iff_forall_isRegularSpace_pullback (pullback.snd f₂ x.hom)
    ((isLocallyOfFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback
      (IsPullback.of_hasPullback f₂ x.hom) hfp)).2 fun L _ hL σ t ↦ ?_
  have ht : AlgebraicSpace.IsQuasiAffineHom (t ≫ x.hom) := by
    have h := AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1
      (AlgebraicSpace.ofHom (t ≫ x.hom))
    rwa [AlgebraicSpace.hom_ofHom] at h
  have hreg := isRegularSpace_pullback_of_isRegularSpace_pullback hS' hf₁ hfl₁ hf₂ hfl₂ hE.dbCoh
    hE.isEquivalenceOn
    (BaseChange.isNoetherianSpace_space hZ (AlgebraicSpace.ofHom (t ≫ x.hom))) (t ≫ x.hom) ht
    (AlgebraicSpace.isRegularSpace_of_isSmoothHom _ (AlgebraicSpace.isSmoothHom_pullback_snd f₁
      (t ≫ x.hom) hsm))
  exact hasEtaleLocalProperty_of_iso B S hS _
    ((ObjectProperty.ι _).mapIso (pullbackLeftPullbackSndIso f₂ x.hom t).symm) hreg

/-- **Proposition 5.7** (`prop:smoothness`).  Let `f₁`, `f₂` be proper flat morphisms to a
Noetherian algebraic space `S'` such that `Y₁` and `Y₂` are Fourier–Mukai `S'`-partners given by
`E ∈ Dᵇ_coh(Y₁ ×_{S'} Y₂)`.  Then `f₁` is smooth if and only if `f₂` is smooth.

Source statement: Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic spaces.
Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $S$-partners given by a kernel
$E\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$.  Then $f_1$ is smooth if, and only if, $f_2$ is
smooth.

The spaces `Y_i` are Noetherian because they are proper over `S'`. -/
@[paper GL26b "prop:smoothness"]
theorem isSmoothHom_iff_of_isFourierMukaiKernel {hZ : B.Contains (⊤_ Scheme.{u})}
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : IsFourierMukaiKernel f₁ f₂ E) : IsSmoothHom f₁ ↔ IsSmoothHom f₂ := by
  obtain ⟨E', hE'⟩ := (exists_isFourierMukaiKernel_iff_areFourierMukaiPartners hS' hf₂ hf₁).2
    (Openness.AreFourierMukaiPartners.symm hS' hf₁ hf₂
      ((exists_isFourierMukaiKernel_iff_areFourierMukaiPartners hS' hf₁ hf₂).1 ⟨E, hE⟩))
  exact ⟨isSmoothHom_of_isFourierMukaiKernel hS' hf₁ hfl₁ hf₂ hfl₂ hE,
    isSmoothHom_of_isFourierMukaiKernel hS' hf₂ hfl₂ hf₁ hfl₁ hE'⟩

end FourierMukai.Invariance
