/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.BaseChangePseudoCoherent
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.NoetherianBaseChange

/-!
# GL26 Theorem 1.5: base change for relative perfectness of a bounded coherent kernel

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §1,
over algebraic spaces.

**Theorem 1.5** (`introthm:base_change`): let `f_i : Y_i ⟶ S` be proper flat morphisms of
Noetherian algebraic spaces.  For any `K ∈ D^b_coh(Y₁ ×_S Y₂)`, the following are equivalent:

1. `K` is relatively perfect over `Y₁`;
2. `L(t')^*K` is relatively perfect over `Y₁ ×_S T` for every morphism `t : T ⟶ S` of Noetherian
   algebraic spaces;
3. for every closed point `p ∈ |S|` there exists a representative `t : Spec k ⟶ S` of `p` such
   that `L(t')^*K` is relatively perfect over `Y₁ ×_S Spec k`;
4. there exists a faithfully flat morphism `T ⟶ S` of Noetherian algebraic spaces such that the
   derived pullback of `K` to `Y₁ ×_S Y₂ ×_S T` is relatively perfect over `Y₁ ×_S T`.

The analogous statement holds for `Y₂` in place of `Y₁`.

## Main results

`isRelPerfOverFst_baseChangeKernel_tfae`, `isRelPerfOverSnd_baseChangeKernel_tfae` (the two cases,
each with flatness of the other morphism only) and `isRelPerfOver_baseChangeKernel_tfae` (both, as
stated).  As in GL26, the theorem is Theorem 6.16
(`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`,
`isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae`,
`isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae`: its items (1), (5), (6)) combined with
Corollary 6.18 (`cor:noetherian_base_change_for_relative_perfectness`,
`isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace`,
`isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace`) for (1) ⇒ (2); (2) ⇒ (3) because the
spectrum of a field is a Noetherian algebraic space and every point has a representative.

`Y₁ ×_S T` is `pullback f₁ t`, `Y₁ ×_S Y₂ ×_S T` is the vertex
`pullback (pullback.snd f₁ t) (pullback.snd f₂ t)` of the cube of Setup 2.20, and "relatively
perfect over `Y₁ ×_S T`" is `IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)`, as in
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Statements.lean`.  "Faithfully
flat" is "flat and surjective on points".  No
other difference.

## Implementation notes

The proof uses Theorem 6.16 (`isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae`,
`isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae`) and Proposition 6.2
(`BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`).

### Non-vacuity

`FourierMukaiTheory/Examples/BaseChange/BoundedCoherent.lean` (the hypotheses are those of Theorem
6.16).

## References

* [GL26] Theorem 1.5.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace DCAG.IntegralTransform DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Theorem 1.5, over `Y₁`** (`introthm:base_change`): let `S'` be a Noetherian algebraic
space, `f₁ : Y₁ ⟶ S'` proper, `f₂ : Y₂ ⟶ S'` proper and flat, and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.
The following are equivalent: (1) `K` is relatively perfect over `Y₁`; (2) `L(t')^*K` is
relatively perfect over `Y₁ ×_{S'} T` for every morphism `t : T ⟶ S'` from a Noetherian algebraic
space; (3) every closed point of `|S'|` has a representative `t : Spec k ⟶ S'` with `L(t')^*K`
relatively perfect over `Y₁ ×_{S'} Spec k`; (4) `L(t')^*K` is relatively perfect over
`Y₁ ×_{S'} T` for some faithfully flat `t : T ⟶ S'` from a Noetherian algebraic space. -/
theorem isRelPerfOverFst_baseChangeKernel_tfae (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom
    f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverFst f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
            (IntegralTransform.baseChangeKernel f₁ f₂ t K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
            (IntegralTransform.baseChangeKernel f₁ f₂ t K)] := by
  have h := isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae
    f₁ f₂
    hS' hf₁ hf₂ hfl₂ hK
  tfae_have 1 → 2 := fun h₁ _ t hT ↦
    isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace
      f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ h₁
  tfae_have 2 → 3 := fun h₂ p _ ↦ (Representative.exists_represents p).imp fun x hx ↦
    ⟨hx, h₂ _ x.hom (isNoetherianSpace_space x)⟩
  tfae_have 3 → 1 := (h.out 5 1).1
  tfae_have 1 ↔ 4 := h.out 1 6
  tfae_finish

/-- **Theorem 1.5, over `Y₂`** (`introthm:base_change`): let `S'` be a Noetherian algebraic
space, `f₁ : Y₁ ⟶ S'` proper and flat, `f₂ : Y₂ ⟶ S'` proper, and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.
The four conditions of `isRelPerfOverFst_baseChangeKernel_tfae`, for `Y₂` in place of `Y₁`, are
equivalent. -/
theorem isRelPerfOverSnd_baseChangeKernel_tfae (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom
    f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverSnd f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
            (IntegralTransform.baseChangeKernel f₁ f₂ t K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
            (IntegralTransform.baseChangeKernel f₁ f₂ t K)] := by
  have h := isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae
    f₁ f₂
    hS' hf₁ hfl₁ hf₂ hK
  tfae_have 1 → 2 := fun h₁ _ t hT ↦
    isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace
      f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ h₁
  tfae_have 2 → 3 := fun h₂ p _ ↦ (Representative.exists_represents p).imp fun x hx ↦
    ⟨hx, h₂ _ x.hom (isNoetherianSpace_space x)⟩
  tfae_have 3 → 1 := (h.out 5 1).1
  tfae_have 1 ↔ 4 := h.out 1 6
  tfae_finish

/-- **Theorem 1.5** (`introthm:base_change`): let `f_i : Y_i ⟶ S'` be proper flat morphisms of
Noetherian algebraic spaces and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  The following are equivalent, for
`Y₁` and (the second list) for `Y₂`:

1. `K` is relatively perfect over `Y_i`;
2. `L(t')^*K` is relatively perfect over `Y_i ×_{S'} T` for every morphism `t : T ⟶ S'` of
   Noetherian algebraic spaces;
3. for every closed point `p ∈ |S'|` there is a representative `t : Spec k ⟶ S'` of `p` such that
   `L(t')^*K` is relatively perfect over `Y_i ×_{S'} Spec k`;
4. there is a faithfully flat morphism `t : T ⟶ S'` of Noetherian algebraic spaces such that
   `L(t')^*K` is relatively perfect over `Y_i ×_{S'} T`.

Source statement: "Let $f_i\colon Y_i \to S$ be proper flat morphisms of Noetherian algebraic
spaces. For any $K\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$, the following are equivalent: (1)
$K$ is relatively perfect over $Y_1$ (2) $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over
$Y_1\times_S T$ for every morphism $t\colon T\to S$ of Noetherian algebraic spaces. (3) for every
closed point $p\in |S|$ there exists a representative $t\colon \operatorname{Spec}(k)\to S$ of $p$
such that $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_S
\operatorname{Spec}(k)$ (4) there exists a faithfully flat morphism $T\to S$ of Noetherian algebraic
spaces such that the derived pullback of $K$ to $Y_1\times_S Y_2\times_S T$ is relatively perfect
over $Y_1\times_S T$. The analogous statement holds for $Y_2$ in place of $Y_1$."  The statement is
the printed one, the cases of `Y₁` and `Y₂` as a conjunction. -/
@[paper GL26 "introthm:base_change"]
theorem isRelPerfOver_baseChangeKernel_tfae (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverFst f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
            (IntegralTransform.baseChangeKernel f₁ f₂ t K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
            (IntegralTransform.baseChangeKernel f₁ f₂ t K)] ∧
    List.TFAE
      [IsRelPerfOverSnd f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
            (IntegralTransform.baseChangeKernel f₁ f₂ t K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
            (IntegralTransform.baseChangeKernel f₁ f₂ t K)] :=
  ⟨isRelPerfOverFst_baseChangeKernel_tfae
      f₁ f₂
      hS' hf₁ hf₂ hfl₂ hK,
    isRelPerfOverSnd_baseChangeKernel_tfae
      f₁ f₂
      hS' hf₁ hfl₁ hf₂ hK⟩

end DCAG.BaseChange
