/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Mates.MonoidalPseudofunctor
import FourierMukai.Equivalence.AdjointBaseChange
import FourierMukai.BaseChange.Adjoints.AdjointKernel

/-!
# Setup 2.20 and the cube hypotheses; GL26 Lemma 10.2 and Proposition 10.5 as printed

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
Setup 2.20 (`setup:fm_cube_pullback`) and §10.1 (`sec:fully_faithful_equivalence`).

## Main results

* `pushQcqs_setupCube`, `pushQcqs_swapCube_setupCube`, `isFlat_setupCube_f'₁`,
  `isFlat_setupCube_f'₂`, `isQuasiCompact_setupCube_t'`, `isQuasiSeparated_setupCube_t'`: in
  Setup 2.20 (`t : T ⟶ S'` a morphism of Noetherian algebraic spaces, `f_i : Y_i ⟶ S'` proper and
  flat), the cube `setupCube f₁ f₂ t` has the properties used by Lemmas 6.11, 10.1, 10.2 and
  Proposition 10.5: the base changes `f'_i`, `g'_i` of the `f_i` are proper (so quasi-compact and
  quasi-separated) and flat, and `t_i`, `t'` are quasi-compact and quasi-separated, their sources
  being Noetherian (proper over a Noetherian space) and their targets quasi-separated.
* `isIso_alphaQc_betaQc_and_mateEquiv_eq_of_setup`: **Lemma 10.2**
  (`lem:integral_transform_is_morphism_of_adjoints`) as printed.
* `isIso_leftMate_alphaQc_rightAdjointKernel`: **Proposition 10.5**
  (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`) in Setup 2.20, for every `K ∈
  D_qc`.

## Implementation notes

The as-printed forms are the general forms (`isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat`,
`isIso_mateEquiv_symm_alphaQc`, which assume the cube hypotheses) at `setupCube`, with the cube
hypotheses derived here.  In Proposition 10.5 the two adjunctions `Φ_K ⊣ Φ_{K^r}` and
`Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K^r}` "which make sense by Proposition 9.3" are arguments (they exist by
Proposition 9.3, `BaseChangeAdjoints.exists_adjunction_rightAdjointKernel` and
`BaseChangeAdjoints.rightAdjointKernel_baseChange`; the conclusion holds for every such pair), and
`K^r = 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` is `BaseChangeAdjoints.rightAdjointKernel`.  The hypotheses
"`t` quasi-affine", "`K ∈ D^b_coh`" and "relatively perfect over `Y₂`" of the proposition are
those under which Proposition 9.3 provides the adjunctions; the proof does not use them.

Tagged inputs: Stacks 08F4, 08F5, 08FA (1), 0A1K/08IR, 0D6D, "flat ⟹ Tor independent" and its
symmetry, 08IN (as for the general forms), and for the cube hypotheses
`AlgebraicGeometry.Space.isNoetherian_of_isProper` (a space proper over a Noetherian space is
Noetherian),
`AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace`,
`AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source` (Stacks 073B, 03KR).

## Tags

Fourier–Mukai transform, base change, mates
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  RelativeFM.FMCube

namespace RelativeFM.Spaces.DescentAscent

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Setup 2.20 implies the cube hypotheses -/

section Hypotheses

variable
  (hZ : B.Contains (⊤_ Scheme.{u}))
  {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- In Setup 2.20 (`setup:fm_cube_pullback`), the pushforwards along `f'₁`, `g'₁`, `t₁`, `t₂` of
`setupCube f₁ f₂ t` are taken along quasi-compact quasi-separated morphisms: `f'₁`, `g'₁` are base
changes of the proper `f₁`, and `Y_i ×_{S'} T` is Noetherian (proper over `T`), so `t_i` is
quasi-compact (Stacks 073B) and quasi-separated (03KR). -/
theorem pushQcqs_setupCube (hS' : IsNoetherianSpace hZ S') (hT : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) : PushQcqs (setupCube f₁ f₂ t) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hY₁T := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ t) hT (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  exact ⟨Kernels.isQuasiCompact_of_isProper (isProperHom_snd hf₁),
    Kernels.isQuasiSeparated_of_isProper (isProperHom_snd hf₁),
    Kernels.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)),
    Kernels.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁)),
    (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) hZ Y₁.2 hY₁.2.1 hY₁T.1 _,
      (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS) hZ
      (pullback f₁ t).2 hY₁T.2.1 _,
    (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) hZ Y₂.2 hY₂.2.1 hY₂T.1 _,
      (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS) hZ
      (pullback f₂ t).2 hY₂T.2.1 _⟩

/-- `pushQcqs_setupCube` for the cube with `Y₁` and `Y₂` exchanged. -/
theorem pushQcqs_swapCube_setupCube (hS' : IsNoetherianSpace hZ S') (hT : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) :
    PushQcqs (swapCube (setupCube f₁ f₂ t)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hY₁T := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ t) hT (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  exact ⟨Kernels.isQuasiCompact_of_isProper (isProperHom_fst hf₂),
    Kernels.isQuasiSeparated_of_isProper (isProperHom_fst hf₂),
    Kernels.isQuasiCompact_of_isProper (isProperHom_fst (isProperHom_snd hf₂)),
    Kernels.isQuasiSeparated_of_isProper (isProperHom_fst (isProperHom_snd hf₂)),
    (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) hZ Y₂.2 hY₂.2.1 hY₂T.1 _,
      (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS) hZ
      (pullback f₂ t).2 hY₂T.2.1 _,
    (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) hZ Y₁.2 hY₁.2.1 hY₁T.1 _,
      (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS) hZ
      (pullback f₁ t).2 hY₁T.2.1 _⟩

/-- In Setup 2.20, `f'₁ : Y₁ ×_{S'} Y₂ ⟶ Y₂` is flat, as a base change of the flat `f₁`. -/
theorem isFlat_setupCube_f'₁ (hfl₁ : IsFlatHom f₁) :
    IsFlat B S hS (setupCube f₁ f₂ t).f'₁.hom :=
  Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂) hfl₁

/-- In Setup 2.20, `f'₂ : Y₁ ×_{S'} Y₂ ⟶ Y₁` is flat, as a base change of the flat `f₂`. -/
theorem isFlat_setupCube_f'₂ (hfl₂ : IsFlatHom f₂) :
    IsFlat B S hS (setupCube f₁ f₂ t).f'₂.hom :=
  Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂).flip hfl₂

/-- In Setup 2.20, `t' : Y₁ ×_{S'} Y₂ ×_{S'} T ⟶ Y₁ ×_{S'} Y₂` is quasi-compact: its source is
Noetherian (proper over `Y₂ ×_{S'} T`) and its target quasi-separated (Stacks 073B). -/
theorem isQuasiCompact_setupCube_t' (hS' : IsNoetherianSpace hZ S') (hT : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) :
    IsQuasiCompact B S hS (setupCube f₁ f₂ t).t'.hom := by
  have hY₂ := isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom hZ
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hY₂T
    (isProperHom_snd (isProperHom_snd hf₁))
  exact (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) hZ (pullback f₁ f₂).2
    hW.2.1 hWT.1 (cubeMap f₁ f₂ t).hom

/-- In Setup 2.20, `t'` is quasi-separated: its source is quasi-separated (Stacks 03KR). -/
theorem isQuasiSeparated_setupCube_t' (hT : IsNoetherianSpace hZ T) (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) :
    IsQuasiSeparated B S hS (setupCube f₁ f₂ t).t'.hom := by
  have hY₂T := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom hZ
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hY₂T
    (isProperHom_snd (isProperHom_snd hf₁))
  exact (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS) hZ
    (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)).2 hWT.2.1
    (cubeMap f₁ f₂ t).hom

end Hypotheses

/-! ### Lemma 10.2 and Proposition 10.5 as printed -/

section AsPrinted

variable
  (hZ : B.Contains (⊤_ Scheme.{u}))
  {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`).  Consider Setup 2.20
(`t : T ⟶ S'` a morphism of Noetherian algebraic spaces, `f_i : Y_i ⟶ S'` proper and flat) and
`K ∈ D_qc(Y₁ ×_{S'} Y₂)`.  The isomorphisms `α^K : L t₂^* Φ_K ⟶ Φ_{L(t')^*K} L t₁^*`
(Lemma 6.11) and `β^K : Φ_K R(t₁)_* ⟶ R(t₂)_* Φ_{L(t')^*K}` (Lemma 10.1) of functors between the
categories `D_qc` are respectively left and right mates under `L t₁^* ⊣ R(t₁)_*` and
`L t₂^* ⊣ R(t₂)_*`.

Source statement: "Consider \Cref{setup:fm_cube_pullback}. Let $K\in
D_{\operatorname{qc}}(Y_1\times_SY_2)$. The isomorphisms $\alpha^K$ and $\beta^K$ of
\Cref{lem:fm_cube_pullback_natural_isomorphism,lem:fm_cube_flat_base_change_natural_isomorphism} are
respectively left and right mates under the diagram: [the square of $\Phi_K$ and
$\Phi_{\mathbf{L}(t^\prime)^\ast K}$ with the adjunctions $\mathbf{L}t_i^\ast \dashv
\mathbf{R}(t_i)_\ast$]"  The statement is the printed one, with the invertibility of `α^K` and `β^K`
included. -/
@[paper GL26 "lem:integral_transform_is_morphism_of_adjoints"]
theorem isIso_alphaQc_betaQc_and_mateEquiv_eq_of_setup (hS' : IsNoetherianSpace hZ S')
    (hT : IsNoetherianSpace hZ T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : Dqc (pullback f₁ f₂) K) :
    let hC := pushQcqs_setupCube hZ f₁ f₂ t hS' hT hf₁ hf₂
    IsIso (alphaQc hC hK) ∧ IsIso (betaQc hC hK) ∧
      mateEquiv (adjQc (setupCube f₁ f₂ t).t₁ hC.qc_t₁ hC.qs_t₁)
          (adjQc (setupCube f₁ f₂ t).t₂ hC.qc_t₂ hC.qs_t₂) (alphaQc hC hK) =
        betaQc hC hK :=
  isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat
    (pushQcqs_setupCube hZ f₁ f₂ t hS' hT hf₁ hf₂) hK
    (isFlat_setupCube_f'₁ f₁ f₂ t hfl₁) (isFlat_setupCube_f'₂ f₁ f₂ t hfl₂)
    (isQuasiCompact_setupCube_t' hZ f₁ f₂ t hS' hT hf₁ hf₂)
    (isQuasiSeparated_setupCube_t' hZ f₁ f₂ t hT hf₁ hf₂)

/-- **Proposition 10.5** (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`).
Consider Setup 2.20 (`t : T ⟶ S'` a morphism of Noetherian algebraic spaces, `f_i : Y_i ⟶ S'`
proper and flat) and let `K ∈ D_qc(Y₁ ×_{S'} Y₂)`, with right-adjoint kernel
`K^r = 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` (Proposition 9.3, `BaseChangeAdjoints.rightAdjointKernel`).  For every
pair of adjunctions `Φ_K ⊣ Φ_{K^r}` and `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K^r}` on `D_qc`, the left mate
`λ^K : Φ_{L(t')^*K} L t₁^* ⟶ L t₂^* Φ_K` of the isomorphism
`α^{K^r} : L t₁^* Φ_{K^r} ⟶ Φ_{L(t')^*K^r} L t₂^*` (Lemma 6.11) is an isomorphism.

Source statement: "Consider \Cref{setup:fm_cube_pullback} where $t$ is quasi-affine.  Let
$K\in D^b_{coh}(Y_1\times_S Y_2)$ be relatively perfect over $Y_2$.  Consider the following
diagram, which makes sense by \Cref{prop:right_adjoint_pullback}: [the square of
$\mathbf{L}t_1^\ast$, $\mathbf{L}t_2^\ast$ with the adjunctions $\Phi_K \dashv \Phi_{K^r}$ and
$\Phi_{\mathbf{L}(t^\prime)^\ast K} \dashv \Phi_{\mathbf{L}(t^\prime)^\ast K^r}$].  Then, under
this diagram, the isomorphism coming from
\Cref{lem:fm_cube_flat_base_change_natural_isomorphism}
$\alpha^{K^r}\colon \mathbf{L}t_1^\ast\Phi_{K^r} \to
\Phi_{\mathbf{L}(t^\prime)^\ast K^r} \mathbf{L}t_2^\ast$ has a left mate
$\lambda^K\colon \Phi_{\mathbf{L}(t^\prime)^\ast K} \mathbf{L}t_1^\ast \to
\mathbf{L}t_2^\ast\Phi_K$ that is an isomorphism."  Holds for every `K ∈ D_qc`, without `t`
quasi-affine and without relative perfectness of `K` over `Y₂`; implies the printed statement,
whose adjunctions are those of Proposition 9.3. -/
@[paper GL26 "prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms"]
theorem isIso_leftMate_alphaQc_rightAdjointKernel (hS' : IsNoetherianSpace hZ S')
    (hT : IsNoetherianSpace hZ T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) (K : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hp : Duality.IsQcqsHom hZ (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) :
    let hC := pushQcqs_setupCube hZ f₁ f₂ t hS' hT hf₁ hf₂
    let hC' := pushQcqs_swapCube_setupCube hZ f₁ f₂ t hS' hT hf₁ hf₂
    let Kr := BaseChangeAdjoints.rightAdjointKernel f₁ f₂ hp adjZ K
    ∀ (adj : PhiQc hC K.property ⊣ PhiQc hC' Kr.property)
      (adj' : PhiTQc hC K.property ⊣ PhiTQc hC' Kr.property),
      IsIso ((mateEquiv adj adj').symm (alphaQc hC' Kr.property)) := by
  intro _ _ _ adj adj'
  exact isIso_mateEquiv_symm_alphaQc (setupCube f₁ f₂ t)
      (pushQcqs_setupCube hZ f₁ f₂ t hS' hT hf₁ hf₂)
      (pushQcqs_swapCube_setupCube hZ f₁ f₂ t hS' hT hf₁ hf₂) K.property
      (BaseChangeAdjoints.rightAdjointKernel f₁ f₂ hp adjZ K).property
      (isFlat_setupCube_f'₁ f₁ f₂ t hfl₁) (isFlat_setupCube_f'₂ f₁ f₂ t hfl₂)
      (isQuasiCompact_setupCube_t' hZ f₁ f₂ t hS' hT hf₁ hf₂)
      (isQuasiSeparated_setupCube_t' hZ f₁ f₂ t hT hf₁ hf₂) adj adj'

end AsPrinted

end RelativeFM.Spaces.DescentAscent
