/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Invariance.RelativelyPerfectFree
public import FourierMukai.Openness.Defs
public import FourierMukai.Openness.PartnerSurjectivity
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback

/-!
# GL26 Corollary 12.5 (1), "in particular": base change of Fourier–Mukai partners

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12.1,
over algebraic spaces.

**Corollary 12.5 (1), last sentence** (`cor:FM_partners_detects_surjectivity`): in Setup 2.20
(`t : T ⟶ S` a morphism of Noetherian algebraic spaces, `f_i : Y_i ⟶ S` proper flat), if `Y₁` and
`Y₂` are Fourier–Mukai `S`-partners, then `Y₁ ×_S T` and `Y₂ ×_S T` are Fourier–Mukai
`T`-partners.

## Main results

* `AreFourierMukaiPartners f₁ f₂`: the definition of GL26 §1 (before Theorem 1.2): there is
  `K ∈ D^b_coh(Y₁ ×_S Y₂)` such that `Φ_K : D_qc(Y₁) ⟶ D_qc(Y₂)` is an equivalence.  (GL26 makes
  the definition for `f₁`, `f₂` proper and flat; these are hypotheses of the results.)
* `isEquivalenceOn_dqc_fibreTransform`: for `K` relatively perfect over each `Y_i`, if `Φ_K` is an
  equivalence on `D_qc`, so is `Φ_{L(t')^*K}`.
* `areFourierMukaiPartners_baseChange`: the statement above.

## Implementation notes

### Proof

Let `K ∈ D^b_coh` with `Φ_K` an equivalence on `D_qc`.  By Remark 2.7
(`Invariance.isRelPerfOver_of_isEquivalenceOn`), `K` is relatively perfect over each
`Y_i`; so `Φ_K` is an equivalence on `D^b_coh` (Lemma 10.9, with Corollary 9.4), hence so is
`Φ_{L(t')^*K}` (Corollary
12.5 (1)), hence `Φ_{L(t')^*K}` is an equivalence on `D_qc` (Lemma 10.9 over `T`, `L(t')^*K` being
pseudo-coherent and relatively perfect over each `Y_i ×_S T` by Corollary 6.18), and
`L(t')^*K ∈ D^b_coh` (Remark 4.2 (1)).

### Results used

Those of `fFOrEquivOn_dbCoh_baseChange_and_surjective_descent` (Proposition 10.12, Theorem 10.13,
Corollary 12.4) and Remark 2.7 (`Invariance.isRelPerfOver_of_isEquivalenceOn`).
Corollary 9.4 (`BaseChange.dbCoh_obj_of_adjunction_transformOver`) is
used by name.

### Non-vacuity

`FourierMukaiExamples/Openness/FibreTransform.lean`.

## References

* [GL26] Corollary 12.5.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Openness

open FourierMukai.IntegralTransform

open FourierMukai.AlgebraicSpace FourierMukai.BaseChange FourierMukai.CategoricalPreliminaries
  FourierMukai.Equivalence FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Partners

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **Corollary 12.5 (1) on `D_qc`** (`cor:FM_partners_detects_surjectivity`): in Setup 2.20, for
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)` relatively perfect over each `Y_i`, if `Φ_K` is an equivalence on
`D_qc`, so is `Φ_{L(t')^*K}`: Lemma 10.9 over `S'` and over `T`, and Corollary 12.5 (1). -/
theorem isEquivalenceOn_dqc_fibreTransform
    (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K) (h1 : IsRelPerfOverFst f₁ f₂ K)
    (h2 : IsRelPerfOverSnd f₁ f₂ K)
    (h : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)) :
    IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t K) := by
  -- `Φ_K` is an equivalence on `D^b_coh` (Lemma 10.9)
  have hKb : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) :=
    ((tfae_fFOrEquivOn_dqc_dbCoh_perf_core f₁ f₂ hS'
      (isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
      (isNoetherianSpace_of_isProperHom f₂ hS' hf₂) hf₁ hf₂ hK.1.2 hK.2 h1 h2).2.2.out 1 2).1 h
  -- so is `Φ_{L(t')^*K}` (Corollary 12.5 (1))
  have hKtb : IsEquivalenceOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ t K) :=
    (fFOrEquivOn_dbCoh_baseChange_and_surjective_descent
      f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ hK.1.2 hK.2 h1 h2 true).1 hKb
  -- `L(t')^*K` over `T` satisfies the hypotheses of Lemma 10.9 (Corollary 6.18)
  exact (tfae_fFOrEquivOn_dqc_dbCoh_perf_core (pullback.snd f₁ t) (pullback.snd f₂ t) hT
    (isNoetherianSpace_of_isProperHom _ hT (isProperHom_snd hf₁))
    (isNoetherianSpace_of_isProperHom _ hT (isProperHom_snd hf₂)) (isProperHom_snd hf₁)
    (isProperHom_snd hf₂)
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (cubeMap f₁ f₂ t) K hK.1.2)
    (isPseudoCoherent_smallEtaleDerivedModulePullback (cubeMap f₁ f₂ t) K hK.2)
    (isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ h1)
    (isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hfl₁ hf₂
      h2)).2.1 hKtb

/-- **Corollary 12.5 (1), "in particular"** (`cor:FM_partners_detects_surjectivity`): in
Setup 2.20 (`t : T ⟶ S'` a morphism of Noetherian algebraic spaces, `f_i : Y_i ⟶ S'` proper
flat), if `Y₁` and `Y₂` are Fourier–Mukai `S'`-partners, then `Y₁ ×_{S'} T` and `Y₂ ×_{S'} T` are
Fourier–Mukai `T`-partners; the kernel is `L(t')^*K`.

From Remark 2.7 (`Invariance.isRelPerfOver_of_isEquivalenceOn`), Proposition 10.12
(`ascent_dbCoh_quasiAffine`), Theorem 10.13 (`tfae_descentAscent`),
Corollary 12.4 (`preimage_fmLocus_eq_and_preimage_FMLocus_eq`) and
Corollary 9.4 (`dbCoh_obj_of_adjunction_transformOver`, used by name); module docstring.

Source statement: "Consider \Cref{setup:fm_cube_pullback}.  Let
$K\in D_{qc}(Y_1 \times_{S} Y_2)$ be pseudocoherent and relatively perfect over each $Y_i$.
(1) If $\Phi_K$ is fully faithful (resp. an equivalence) on $D^b_{coh}$, then so is
$\Phi_{\mathbf{L}(t^\prime)^\ast K}$.  In particular, if $Y_1$ and $Y_2$ are Fourier--Mukai
$S$-partners, then $Y_1\times_S T$ and $Y_2\times_S T$ are Fourier--Mukai $T$-partners.
(2) Suppose $t$ is surjective.  If $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is fully faithful (resp.
an equivalence) on $D^b_{coh}$, then so is $\Phi_K$."  This is the "in particular" clause of (1). -/
@[paper GL26 "cor:FM_partners_detects_surjectivity" "(in particular)"]
theorem areFourierMukaiPartners_baseChange
    (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (h : AreFourierMukaiPartners f₁ f₂) :
    AreFourierMukaiPartners (pullback.snd f₁ t) (pullback.snd f₂ t) := by
  obtain ⟨K, hK, hKe⟩ := h
  have hY₁ := isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  -- Remark 2.7: `K` is relatively perfect over each `Y_i`
  obtain ⟨h1, h2⟩ := Invariance.isRelPerfOver_of_isEquivalenceOn f₁ f₂ hS' hY₁ hY₂ hf₁
    hf₂ K (BaseChange.dminusCoh_of_isPseudoCoherent hW hK.1.2 hK.2) (Or.inl hKe)
  have hKt₁ := isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace
    f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ h1
  exact ⟨IntegralTransform.baseChangeKernel f₁ f₂ t K,
    ⟨RelativelyPerfect.dbqc_of_isRelativelyPerfect _ hKt₁,
      isPseudoCoherent_smallEtaleDerivedModulePullback (cubeMap f₁ f₂ t) K hK.2⟩,
    isEquivalenceOn_dqc_fibreTransform f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ hK h1 h2 hKe⟩

end Partners

end FourierMukai.Openness
