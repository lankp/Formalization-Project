/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.MonoidalPseudofunctor
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.AdjointKernel
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.AdjointBaseChange

/-!
# Setup 2.20 and the cube hypotheses; GL26 Lemma 10.2 and Proposition 10.5 as printed

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
Setup 2.20 (`setup:fm_cube_pullback`) and §10.1 (`sec:fully_faithful_equivalence`).

## Main results

* `isIso_alphaQc_betaQc_and_mateEquiv_eq_of_setup`: **Lemma 10.2**
  (`lem:integral_transform_is_morphism_of_adjoints`) as printed.
* `isIso_leftMate_alphaQc_rightAdjointKernel`: **Proposition 10.5**
  (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`) in Setup 2.20, for every `K ∈
  D_qc`.

## Implementation notes

The as-printed forms are the general forms (`isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat`,
`isIso_mateEquiv_symm_alphaQc`, which assume the cube hypotheses) at `setupCube`, where the cube
hypotheses hold (`pushQcqs_setupCube` and the lemmas after it, in
`FourierMukaiTheory/Equivalence/AdjointBaseChange.lean`).  In Proposition 10.5 the
two adjunctions `Φ_K ⊣ Φ_{K^r}` and `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K^r}` "which make sense by
Proposition 9.3" are arguments (they exist by Proposition 9.3,
`BaseChange.exists_adjunction_rightAdjointKernel` and
`BaseChange.rightAdjointKernel_baseChange`; the conclusion holds for every such pair), and
`K^r = 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` is `BaseChange.rightAdjointKernel`.  The hypotheses
"`t` quasi-affine", "`K ∈ D^b_coh`" and "relatively perfect over `Y₂`" of the proposition are
those under which Proposition 9.3 provides the adjunctions; the proof does not use them.

The proof uses Stacks 08F4, 08F5, 08FA (1), 0A1K/08IR, 0D6D, "flat ⟹ Tor independent" and its
symmetry, 08IN (as for the general forms), and for the cube hypotheses
`AlgebraicGeometry.Space.isNoetherian_of_isProper` (a space proper over a Noetherian space is
Noetherian), `AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace`,
`AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source` (Stacks 073B, 03KR).

## References

* [GL26] Lemma 10.2, Proposition 10.5.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03KR, 073B, 08F4, 08F5, 08FA.

## Tags

Fourier–Mukai transform, base change, mates
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Equivalence

open DCAG.AlgebraicSpace DCAG.BaseChange DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Lemma 10.2 and Proposition 10.5 as printed -/

section AsPrinted

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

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
theorem isIso_alphaQc_betaQc_and_mateEquiv_eq_of_setup (hS' : IsNoetherianSpace S')
    (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : Dqc (pullback f₁ f₂) K) :
    let hC := pushQcqs_setupCube f₁ f₂ t hS' hT hf₁ hf₂
    IsIso (alphaQc hC hK) ∧ IsIso (betaQc hC hK) ∧
      mateEquiv (adjQc (setupCube f₁ f₂ t).t₁ hC.qc_t₁ hC.qs_t₁)
          (adjQc (setupCube f₁ f₂ t).t₂ hC.qc_t₂ hC.qs_t₂) (alphaQc hC hK) =
        betaQc hC hK :=
  isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat
    (pushQcqs_setupCube f₁ f₂ t hS' hT hf₁ hf₂) hK
    (isFlat_setupCube_f'₁ f₁ f₂ t hfl₁) (isFlat_setupCube_f'₂ f₁ f₂ t hfl₂)
    (isQuasiCompact_setupCube_t' f₁ f₂ t hS' hT hf₁ hf₂)
    (isQuasiSeparated_setupCube_t' f₁ f₂ t hT hf₁ hf₂)

/-- **Proposition 10.5** (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`).
Consider Setup 2.20 (`t : T ⟶ S'` a morphism of Noetherian algebraic spaces, `f_i : Y_i ⟶ S'`
proper and flat) and let `K ∈ D_qc(Y₁ ×_{S'} Y₂)`, with right-adjoint kernel
`K^r = 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` (Proposition 9.3, `BaseChange.rightAdjointKernel`).  For every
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
theorem isIso_leftMate_alphaQc_rightAdjointKernel (hS' : IsNoetherianSpace S')
    (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) (K : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hp : Duality.IsQcqsHom (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) :
    let hC := pushQcqs_setupCube f₁ f₂ t hS' hT hf₁ hf₂
    let hC' := pushQcqs_swapCube_setupCube f₁ f₂ t hS' hT hf₁ hf₂
    let Kr := BaseChange.rightAdjointKernel f₁ f₂ hp adjZ K
    ∀ (adj : PhiQc hC K.property ⊣ PhiQc hC' Kr.property)
      (adj' : PhiTQc hC K.property ⊣ PhiTQc hC' Kr.property),
      IsIso ((mateEquiv adj adj').symm (alphaQc hC' Kr.property)) := by
  intro _ _ _ adj adj'
  exact isIso_mateEquiv_symm_alphaQc (setupCube f₁ f₂ t)
      (pushQcqs_setupCube f₁ f₂ t hS' hT hf₁ hf₂)
      (pushQcqs_swapCube_setupCube f₁ f₂ t hS' hT hf₁ hf₂) K.property
      (BaseChange.rightAdjointKernel f₁ f₂ hp adjZ K).property
      (isFlat_setupCube_f'₁ f₁ f₂ t hfl₁) (isFlat_setupCube_f'₂ f₁ f₂ t hfl₂)
      (isQuasiCompact_setupCube_t' f₁ f₂ t hS' hT hf₁ hf₂)
      (isQuasiSeparated_setupCube_t' f₁ f₂ t hT hf₁ hf₂) adj adj'

end AsPrinted

end DCAG.Equivalence
