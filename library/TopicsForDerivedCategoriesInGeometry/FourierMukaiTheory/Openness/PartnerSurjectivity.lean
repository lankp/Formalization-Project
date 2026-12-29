/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.BaseChangePseudoCoherent
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.NoetherianBaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.AdjointBaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.DescentAscent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.DescentClosedFibres
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Deformation

/-!
# GL26 Corollary 12.5: full faithfulness and Noetherian base change

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12.1
(`sec:loci_rel_perf`), over algebraic spaces.

**Corollary 12.5** (`cor:FM_partners_detects_surjectivity`): in Setup 2.20
(`setup:fm_cube_pullback`), let `K ∈ D_qc(Y₁ ×_S Y₂)` be pseudocoherent and relatively perfect
over each `Y_i`.

1. If `Φ_K` is fully faithful (resp. an equivalence) on `D^b_coh`, then so is `Φ_{L(t')^*K}`.
2. Suppose `t` is surjective.  If `Φ_{L(t')^*K}` is fully faithful (resp. an equivalence) on
   `D^b_coh`, then so is `Φ_K`.

## Main definitions

* `ffLocus equiv f₁ f₂ K`: `fm(K)` for `equiv = false`, `FM(K)` for `equiv = true`
  (`ffLocus_false`, `ffLocus_true`).

## Main results

* `fFOrEquivOn_dbCoh_baseChange_and_surjective_descent`: both parts, for "fully faithful"
  (`equiv = false`) and "an equivalence"
  (`equiv = true`), from the results listed below.
* `ffLocus_eq_univ_iff`: `Φ_K` is fully faithful (an equivalence) on `D^b_coh` iff
  `fm(K) = |S|` (resp. `FM(K) = |S|`).
* `fibreTransform_dqc_of_dbCoh`, `fibreTransform_dbCoh_of_dqc`: Lemma 10.9
  (`lem:equivalences_induced`) for the fibre of `Φ_K` at a representative.

The "in particular" clause of part 1 (Fourier–Mukai partners) rests on Remark 2.7
(`rem:rel_perfect_is_free`); it is `areFourierMukaiPartners_baseChange`
(`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/Partners.lean`).

## Implementation notes

### Non-vacuity

`FourierMukaiTheory/Examples/Openness/FibreTransform.lean`.

## References

* [GL26] Corollaries 9.4 and 12.5.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 09TF.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Openness

open DCAG.AlgebraicSpace

open DCAG.BaseChange DCAG.CategoricalPreliminaries DCAG.Equivalence
  DCAG.IntegralTransform DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The loci, for both readings -/

section Locus

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- `fm(K)` (`equiv = false`), resp. `FM(K)` (`equiv = true`) of Definition 12.1
(`def:fm_locus`): the points at which `Φ_K` is fully faithful, resp. an equivalence. -/
def ffLocus (equiv : Bool) (K : D B S hS (pullback f₁ f₂)) : Set (Pts S') :=
  {p | ∃ x : Representative S', x.Represents p ∧
    FFOrEquivOn equiv (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)}

/-- For the value `false` of the parameter, `ffLocus` is the locus `fm(K)` of full faithfulness. -/
theorem ffLocus_false (K : D B S hS (pullback f₁ f₂)) :
    ffLocus f₁ f₂ false K = fmLocus f₁ f₂ K := rfl

/-- For the value `true` of the parameter, `ffLocus` is the locus `FM(K)` of equivalences. -/
theorem ffLocus_true (K : D B S hS (pullback f₁ f₂)) :
    ffLocus f₁ f₂ true K = FMLocus f₁ f₂ K := rfl

end Locus

/-! ### Lemma 10.9 for a fibre -/

section Fibre

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- The fibre of `Φ_K` at a representative: fully faithful (an equivalence) on `D^b_coh` implies
so on `D_qc` (`Equivalence.tfae_fFOrEquivOn_dqc_dbCoh_perf_representative`). -/
theorem fibreTransform_dqc_of_dbCoh (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (x : Representative S')
    (equiv : Bool)
    (h : FFOrEquivOn equiv (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)) :
    FFOrEquivOn equiv (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K) := by
  have hL := tfae_fFOrEquivOn_dqc_dbCoh_perf_representative
    f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc
    h1 h2 x
  cases equiv
  · exact (hL.1.out 1 2).2 h
  · exact hL.2.1 h

/-- The fibre of `Φ_K` at a representative: fully faithful (an equivalence) on `D_qc` implies so
on `D^b_coh` (`Equivalence.tfae_fFOrEquivOn_dqc_dbCoh_perf_representative`; Corollary 9.4,
`dbCoh_obj_of_adjunction_transformOver`, for "an equivalence"). -/
theorem fibreTransform_dbCoh_of_dqc (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (x : Representative S')
    (equiv : Bool)
    (h : FFOrEquivOn equiv (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)) :
    FFOrEquivOn equiv (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K) := by
  have hL := tfae_fFOrEquivOn_dqc_dbCoh_perf_representative
    f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc
    h1 h2 x
  cases equiv
  · exact (hL.1.out 1 2).1 h
  · exact (hL.2.2.out 1 2).1 h

/-- **`Φ_K` is fully faithful (an equivalence) on `D^b_coh` iff `fm(K) = |S'|`
(resp. `FM(K) = |S'|`)** (the first step of the proof of Corollary 12.5): in Setup 2.20, for
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i`.  "⇒" is
Proposition 10.12 (`ascent_dbCoh_quasiAffine`) and Lemma 10.9 for the fibres; "⇐" is Lemma 10.9 for
the fibres and
Theorem 10.13, (4) ⇒ (1) (`tfae_descentAscent`). -/
theorem ffLocus_eq_univ_iff (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool) :
    FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) ↔
      ffLocus f₁ f₂ equiv K = Set.univ := by
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun p ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x : Representative S', x.Represents p := Quot.exists_rep p
    exact ⟨x, hx, fibreTransform_dqc_of_dbCoh
      f₁ f₂ hS' hf₁
      hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 x equiv
      (Equivalence.ascent_dbCoh_quasiAffine f₁ f₂ x.hom hS' (isNoetherianSpace_space x) hf₁
        hfl₁ hf₂ hfl₂
        (AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1 x) K hKq hKpc h1 h2 equiv h)⟩
  · refine ((Equivalence.tfae_descentAscent f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc h1 h2
      equiv).out 4 1).1
      fun p _ ↦ ?_
    obtain ⟨x, hx, hxK⟩ : p ∈ ffLocus f₁ f₂ equiv K := h ▸ Set.mem_univ p
    exact ⟨x, hx, fibreTransform_dbCoh_of_dqc
      f₁ f₂ hS' hf₁
      hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 x equiv hxK⟩

end Fibre

/-! ### Corollary 12.5 -/

section Corollary

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **Corollary 12.4 for both loci** (`preimage_fmLocus_eq_and_preimage_FMLocus_eq`):
in Setup 2.20, for `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i`,
`|t|⁻¹(fm(K)) = fm(L(t')^*K)` and `|t|⁻¹(FM(K)) = FM(L(t')^*K)`. -/
theorem preimage_ffLocus_eq (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool) :
    ptsMap t ⁻¹' ffLocus f₁ f₂ equiv K =
      ffLocus (pullback.snd f₁ t) (pullback.snd f₂ t) equiv
        (IntegralTransform.baseChangeKernel f₁ f₂ t K) := by
  have h := preimage_fmLocus_eq_and_preimage_FMLocus_eq f₁ f₂ t hS' hf₁ hfl₁ hf₂ hfl₂ K hKq
    hKpc h1 h2
  cases equiv
  · exact h.1
  · exact h.2

/-- In Setup 2.20, for `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each
`Y_i`, `Φ_{L(t')^*K}` is fully faithful (resp. an equivalence) on `D^b_coh` if and only if
`fm(L(t')^*K) = |T|` (resp. `FM(L(t')^*K) = |T|`): `ffLocus_eq_univ_iff` over `T`, the kernel
`L(t')^*K` being relatively perfect over each `Y_i ×_{S'} T` (Corollary 6.18). -/
theorem ffLocus_baseChangeKernel_eq_univ_iff
    (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool) :
    FFOrEquivOn equiv (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ t K) ↔
      ffLocus (pullback.snd f₁ t) (pullback.snd f₂ t) equiv
        (IntegralTransform.baseChangeKernel f₁ f₂ t K) = Set.univ :=
  ffLocus_eq_univ_iff (pullback.snd f₁ t) (pullback.snd f₂ t) hT (isProperHom_snd hf₁)
    (IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ t) hfl₁)
    (isProperHom_snd hf₂)
    (IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₂ t) hfl₂)
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (cubeMap f₁ f₂ t) K hKq)
    (isPseudoCoherent_smallEtaleDerivedModulePullback (cubeMap f₁ f₂ t) K hKpc)
    (isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ h1)
    (isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ h2) equiv

/-- **Corollary 12.5** (`cor:FM_partners_detects_surjectivity`): in Setup 2.20 (`t : T ⟶ S'` a
morphism of Noetherian algebraic spaces, `f_i : Y_i ⟶ S'` proper flat), let
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over each `Y_i`.

1. If `Φ_K` is fully faithful (resp. an equivalence) on `D^b_coh`, then so is `Φ_{L(t')^*K}`.
2. If `t` is surjective and `Φ_{L(t')^*K}` is fully faithful (resp. an equivalence) on `D^b_coh`,
   then so is `Φ_K`.

From Proposition 10.12 (`ascent_dbCoh_quasiAffine`), Theorem 10.13 (`tfae_descentAscent`), Corollary
12.4 (`preimage_fmLocus_eq_and_preimage_FMLocus_eq`) and, for "an equivalence", Corollary 9.4
(`dbCoh_obj_of_adjunction_transformOver`).  The "in particular" clause of part 1 is
`areFourierMukaiPartners_baseChange`
(`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/Partners.lean`).

Source statement: "Consider \Cref{setup:fm_cube_pullback}.  Let
$K\in D_{qc}(Y_1 \times_{S} Y_2)$ be pseudocoherent and relatively perfect over each $Y_i$.
(1) If $\Phi_K$ is fully faithful (resp. an equivalence) on $D^b_{coh}$, then so is
$\Phi_{\mathbf{L}(t^\prime)^\ast K}$.  In particular, if $Y_1$ and $Y_2$ are Fourier--Mukai
$S$-partners, then $Y_1\times_S T$ and $Y_2\times_S T$ are Fourier--Mukai $T$-partners.
(2) Suppose $t$ is surjective.  If $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is fully faithful (resp.
an equivalence) on $D^b_{coh}$, then so is $\Phi_K$." -/
@[paper GL26 "cor:FM_partners_detects_surjectivity"]
theorem fFOrEquivOn_dbCoh_baseChange_and_surjective_descent
    (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool) :
    (FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) →
        FFOrEquivOn equiv (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ t K)) ∧
      (IsSurjective B S hS t.hom →
        FFOrEquivOn equiv (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ t K) →
        FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) := by
  have hS := ffLocus_eq_univ_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 equiv
  have hTT := ffLocus_baseChangeKernel_eq_univ_iff f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1
    h2 equiv
  -- Corollary 12.4
  have h124 := preimage_ffLocus_eq f₁ f₂ t hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 equiv
  refine ⟨fun h ↦ hTT.2 ?_, fun hsurj h ↦ hS.2 (Set.eq_univ_of_forall fun p ↦ ?_)⟩
  · rw [← h124, hS.1 h, Set.preimage_univ]
  · obtain ⟨q, rfl⟩ := hsurj p
    have hq : q ∈ ptsMap t ⁻¹' ffLocus f₁ f₂ equiv K := by
      rw [h124, hTT.1 h]
      exact Set.mem_univ q
    exact hq

end Corollary

end DCAG.Openness
