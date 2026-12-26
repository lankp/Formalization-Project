/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.BoundedCoherent.Reflecting
import FourierMukai.BaseChange.BoundedCoherent.QuasiAffineBaseChange
import FourierMukai.AlgebraicSpace.Points.QuasiAffine
import FourierMukai.AlgebraicSpace.Points.ClosedPoints
import FourierMukai.AlgebraicSpace.Conservative.NonVacuity

/-!
# GL26 Theorem 6.16: relative perfectness of a bounded pseudo-coherent kernel and base change

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.

**Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`): let `S` be a
Noetherian algebraic space and `f₁ : Y₁ ⟶ S`, `f₂ : Y₂ ⟶ S` proper morphisms with `f₂` (resp.
`f₁`) flat; for a morphism `t : T ⟶ S`, consider the cube (`diag:fm_cube_pullback`) obtained by
base change along `t`.  Let `K ∈ D^b_coh(Y₁ ×_S Y₂)`.  The following are equivalent:

1. `K` is relatively perfect over `Y₁` (resp. `Y₂`);
2. `L(t')^*K` is relatively perfect over `Y₁ ×_S T` (resp. `Y₂ ×_S T`) for every quasi-affine
   morphism `t : T ⟶ S` from a Noetherian algebraic space;
3. `L(t')^*K` is relatively perfect over `Y₁ ×_S Spec k` (resp. `Y₂ ×_S Spec k`) for all
   morphisms `t : Spec k ⟶ S` from a field;
4. for each closed point `p ∈ |S|`, the same for all `t : Spec k ⟶ S` representing `p`;
5. for each closed point `p ∈ |S|`, the same for some `t : Spec k ⟶ S` representing `p`;
6. `L(t')^*K` is relatively perfect over `Y₁ ×_S T` (resp. `Y₂ ×_S T`) for some faithfully flat
   morphism `t : T ⟶ S` of Noetherian algebraic spaces.

(GL26's labels: `…_affine1`, `…_affine2`, `…_affine3`, `…_affine3_closed`,
`…_affine3_closed_some`, `…_affine4`.)

## What is proved

* `isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae`,
  `isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae` (GL26's theorem, `f₂`, resp. `f₁`, flat): the
  equivalence of the six conditions, from GL26 Proposition 6.2
  (`BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), which enters only through (5) ⇒
  (1) (Proposition 6.15 (3), `isRelPerfOverFst_of_closedFibres`,
  `isRelPerfOverSnd_of_closedFibres`).
* **Without Proposition 6.2**: (1) ⇒ (2) ⇒ (3) ⇒ (4) ⇒ (5) and (1) ⇔ (6)
  (`isRelPerfOverFst_baseChangeKernel_quasiAffine_and_fibres`,
  `isRelPerfOverSnd_baseChangeKernel_quasiAffine_and_fibres`,
  `isRelPerfOverFst_iff_exists_faithfullyFlat_baseChangeKernel`,
  `isRelPerfOverSnd_iff_exists_faithfullyFlat_baseChangeKernel`), from theorems of AxiomMath and
  GL26 Lemma 4.4 (`RelativelyPerfect.pushReflectsBounded_of_isQuasiAffineHom`).
* A morphism `Spec k ⟶ X` from a field to a quasi-separated algebraic space is quasi-affine
  (Stacks 09TF: `AlgebraicSpace.Representative.isQuasiAffineHom_hom`).

## Proof

* (1) ⇒ (2): `isRelPerfOverFst_baseChangeKernel`, `isRelPerfOverSnd_baseChangeKernel`
  (Proposition 4.5 for the tor-independent face of the cube,
  `FourierMukai/BaseChange/BoundedCoherent/QuasiAffineBaseChange.lean`).
* (2) ⇒ (3): `Spec k` is a Noetherian algebraic space and `t` is quasi-affine, `S` being
  quasi-separated (Stacks 09TF).
* (3) ⇒ (4) ⇒ (5): clear (every point has a representative).
* (5) ⇒ (1): Proposition 6.15 (3).
* (1) ⇒ (6): `t = 𝟙_S`, which is quasi-affine, flat and surjective, and (1) ⇒ (2).
* (6) ⇒ (1): Proposition 6.15 (1).

"Faithfully flat" is "flat and surjective on points" (AxiomMath's `IsFlat`, `IsSurjective`); a
morphism from a field is a `AlgebraicSpace.Representative`.

## Rendering

GL26's theorem is `isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae` (over `Y₁`, `f₂` flat) and
`isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae` (over `Y₂`, `f₁` flat).

## Non-vacuity

`FourierMukaiExamples/BaseChange/BoundedCoherent.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Theorem

variable (hZ : B.Contains (⊤_ Scheme.{u}))
  -- Proposition 6.15 (1)
  -- (1) ⇒ (2)
  -- (2) ⇒ (3)
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

include hZ in
/-- **Theorem 6.16, (1) ⇒ (2) ⇒ (3) ⇒ (4) ⇒ (5), over `Y₁`**
(`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), without Proposition 6.2: for
`S'` Noetherian, `f₁` proper, `f₂` proper and flat, if `K` is relatively perfect over `Y₁`, then
`L(t')^*K` is relatively perfect over `Y₁ ×_{S'} T` for every quasi-affine `t : T ⟶ S'` from a
Noetherian algebraic space, and for every `t : Spec k ⟶ S'` from a field. -/
theorem isRelPerfOverFst_baseChangeKernel_quasiAffine_and_fibres (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : IsRelPerfOverFst f₁ f₂ K) :
    (∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
      AlgebraicSpace.IsQuasiAffineHom t →
        IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
          (IntegralTransform.baseChangeKernel f₁ f₂ t K)) ∧
      ∀ x : Representative S', IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K) := by
  have h₂ : ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
      AlgebraicSpace.IsQuasiAffineHom t →
      IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
        (IntegralTransform.baseChangeKernel f₁ f₂ t K) :=
    fun _ t hT ht => isRelPerfOverFst_baseChangeKernel hZ
      f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ ht hK
  exact ⟨h₂, fun x => h₂ _ x.hom (isNoetherianSpace_space hZ x)
    (AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1 x)⟩

include hZ in
/-- **Theorem 6.16, (1) ⇒ (2) ⇒ (3) ⇒ (4) ⇒ (5), over `Y₂`**, without Proposition 6.2: as
`isRelPerfOverFst_baseChangeKernel_quasiAffine_and_fibres`, for `f₁` proper and flat and `f₂`
proper. -/
theorem isRelPerfOverSnd_baseChangeKernel_quasiAffine_and_fibres (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : IsRelPerfOverSnd f₁ f₂ K) :
    (∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
      AlgebraicSpace.IsQuasiAffineHom t →
        IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
          (IntegralTransform.baseChangeKernel f₁ f₂ t K)) ∧
      ∀ x : Representative S', IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K) := by
  have h₂ : ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
      AlgebraicSpace.IsQuasiAffineHom t →
      IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
        (IntegralTransform.baseChangeKernel f₁ f₂ t K) :=
    fun _ t hT ht => isRelPerfOverSnd_baseChangeKernel hZ
      f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ ht hK
  exact ⟨h₂, fun x => h₂ _ x.hom (isNoetherianSpace_space hZ x)
    (AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1 x)⟩

include hZ in
/-- **Theorem 6.16, (1) ⇔ (6), over `Y₁`**
(`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), without Proposition 6.2: for
`S'` Noetherian, `f₁` proper, `f₂` proper and flat and `K ∈ D_qc(Y₁ ×_{S'} Y₂)`, `K` is relatively
perfect over `Y₁` iff `L(t')^*K` is relatively perfect over `Y₁ ×_{S'} T` for some faithfully flat
`t : T ⟶ S'` of Noetherian algebraic spaces.  "⇒": `t = 𝟙`; "⇐": Proposition 6.15 (1). -/
theorem isRelPerfOverFst_iff_exists_faithfullyFlat_baseChangeKernel (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : Dqc _ K) :
    IsRelPerfOverFst f₁ f₂ K ↔
      ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
        IsSurjective B S hS t.hom ∧
        IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
          (IntegralTransform.baseChangeKernel f₁ f₂ t K) :=
  ⟨fun h => ⟨S', 𝟙 S', hS', isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS _),
      AlgebraicSpace.isSurjective_id S',
      isRelPerfOverFst_baseChangeKernel hZ
        f₁ f₂ (𝟙 S') hS' hS' hf₁ hf₂ hfl₂ (isQuasiAffineHom_id S') h⟩,
    fun ⟨_, t, _, ht, hts, h⟩ =>
      isRelPerfOverFst_of_faithfullyFlat_baseChangeKernel f₁ f₂ t ht
          hts hK h⟩

include hZ in
/-- **Theorem 6.16, (1) ⇔ (6), over `Y₂`**, without Proposition 6.2: as
`isRelPerfOverFst_iff_exists_faithfullyFlat_baseChangeKernel`, for `f₁` proper and flat and `f₂`
proper. -/
theorem isRelPerfOverSnd_iff_exists_faithfullyFlat_baseChangeKernel (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : Dqc _ K) :
    IsRelPerfOverSnd f₁ f₂ K ↔
      ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
        IsSurjective B S hS t.hom ∧
        IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
          (IntegralTransform.baseChangeKernel f₁ f₂ t K) :=
  ⟨fun h => ⟨S', 𝟙 S', hS', isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS _),
      AlgebraicSpace.isSurjective_id S',
      isRelPerfOverSnd_baseChangeKernel hZ
        f₁ f₂ (𝟙 S') hS' hS' hf₁ hfl₁ hf₂ (isQuasiAffineHom_id S') h⟩,
    fun ⟨_, t, _, ht, hts, h⟩ =>
      isRelPerfOverSnd_of_faithfullyFlat_baseChangeKernel f₁ f₂ t ht
          hts hK h⟩

/-! ### The equivalence of the six conditions -/

include hZ in
/-- **Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), over
`Y₁`, from Proposition 6.2 (`BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`, used
only for (5) ⇒ (1)).  Let `S'` be a Noetherian
algebraic space, `f₁ : Y₁ ⟶ S'` proper, `f₂ : Y₂ ⟶ S'` proper and flat and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  The six conditions of the theorem for `Y₁` are equivalent (module
docstring, in GL26's order).  As stated in GL26.

Source statement: "Let $S$ be a Noetherian algebraic space, and let $f_1\colon Y_1 \to S$ and
$f_2\colon Y_2 \to S$ be proper morphisms of algebraic spaces with $f_2$ (resp.\ $f_1$) flat. For a
morphism $t\colon T \to S$ of algebraic spaces, consider the commutative diagram
\eqref{diag:fm_cube_pullback} obtained by base change along $t$. Let $K\in
D^b_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$. Then the following are equivalent: (1) $K$ is
relatively perfect over $Y_1$ (resp.\ $Y_2$) (2) $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect
over $Y_1\times_{S} T$ (resp.\ $Y_2 \times_{S} T$) for every quasi-affine morphism $t$ from a
Noetherian algebraic space (3) $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over
$Y_1\times_{S} \operatorname{Spec}(k)$ (resp.\ $Y_2\times_{S} \operatorname{Spec}(k)$) for all
morphisms $t\colon \operatorname{Spec}(k)\to S$ from a field (4) For each closed point $p\in |S|$,
$\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} \operatorname{Spec}(k)$
(resp.\ $Y_2\times_{S} \operatorname{Spec}(k)$) for all morphisms $t\colon \operatorname{Spec}(k)\to
S$ representing $p$ (5) For each closed point $p\in |S|$, $\mathbf{L}(t^\prime)^\ast K$ is
relatively perfect over $Y_1\times_{S} \operatorname{Spec}(k)$ (resp.\ $Y_2\times_{S}
\operatorname{Spec}(k)$) for some morphism $t\colon \operatorname{Spec}(k)\to S$ representing $p$
(6) $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} T$ (resp.\
$Y_2\times_{S} T$) for some faithfully flat morphism $t\colon T\to S$ of Noetherian algebraic
spaces."  This declaration is the case over `Y₁`. -/
@[paper GL26 "thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine" "(over Y₁)"]
theorem isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae (hS' : IsNoetherianSpace hZ S') (hf₁ :
    IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverFst f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
          AlgebraicSpace.IsQuasiAffineHom t →
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
            (IntegralTransform.baseChangeKernel f₁ f₂ t K),
        ∀ x : Representative S', IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
          (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∀ x : Representative S', x.Represents p →
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
            (IntegralTransform.baseChangeKernel f₁ f₂ t K)] := by
  tfae_have 1 → 2 := fun h =>
    (isRelPerfOverFst_baseChangeKernel_quasiAffine_and_fibres hZ
      f₁ f₂ hS' hf₁ hf₂ hfl₂ h).1
  tfae_have 2 → 3 := fun h x =>
    h _ x.hom (isNoetherianSpace_space hZ x)
      (AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1 x)
  tfae_have 3 → 4 := fun h _ _ x _ => h x
  tfae_have 4 → 5 := fun h p hp =>
    (Representative.exists_represents p).imp fun x hx => ⟨hx, h p hp x hx⟩
  tfae_have 5 → 1 := isRelPerfOverFst_of_closedFibres
    hZ f₁ f₂ hS' hf₁ hf₂ hfl₂ hK
  tfae_have 1 ↔ 6 :=
    isRelPerfOverFst_iff_exists_faithfullyFlat_baseChangeKernel hZ
      f₁ f₂ hS' hf₁ hf₂ hfl₂ hK.1.2
  tfae_finish

include hZ in
/-- **Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), over
`Y₂`, from Proposition 6.2 (`BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`, used
only for (5) ⇒ (1)).  Let `S'` be a Noetherian
algebraic space, `f₁ : Y₁ ⟶ S'` proper and flat, `f₂ : Y₂ ⟶ S'` proper and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  The six conditions of the theorem for `Y₂` are equivalent.  As
stated in GL26.

Source statement: "Let $S$ be a Noetherian algebraic space, and let $f_1\colon Y_1 \to S$ and
$f_2\colon Y_2 \to S$ be proper morphisms of algebraic spaces with $f_2$ (resp.\ $f_1$) flat. For a
morphism $t\colon T \to S$ of algebraic spaces, consider the commutative diagram
\eqref{diag:fm_cube_pullback} obtained by base change along $t$. Let $K\in
D^b_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$. Then the following are equivalent: (1) $K$ is
relatively perfect over $Y_1$ (resp.\ $Y_2$) (2) $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect
over $Y_1\times_{S} T$ (resp.\ $Y_2 \times_{S} T$) for every quasi-affine morphism $t$ from a
Noetherian algebraic space (3) $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over
$Y_1\times_{S} \operatorname{Spec}(k)$ (resp.\ $Y_2\times_{S} \operatorname{Spec}(k)$) for all
morphisms $t\colon \operatorname{Spec}(k)\to S$ from a field (4) For each closed point $p\in |S|$,
$\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} \operatorname{Spec}(k)$
(resp.\ $Y_2\times_{S} \operatorname{Spec}(k)$) for all morphisms $t\colon \operatorname{Spec}(k)\to
S$ representing $p$ (5) For each closed point $p\in |S|$, $\mathbf{L}(t^\prime)^\ast K$ is
relatively perfect over $Y_1\times_{S} \operatorname{Spec}(k)$ (resp.\ $Y_2\times_{S}
\operatorname{Spec}(k)$) for some morphism $t\colon \operatorname{Spec}(k)\to S$ representing $p$
(6) $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} T$ (resp.\
$Y_2\times_{S} T$) for some faithfully flat morphism $t\colon T\to S$ of Noetherian algebraic
spaces."  This declaration is the case over `Y₂` (the "resp."). -/
@[paper GL26 "thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine" "(over Y₂)"]
theorem isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae (hS' : IsNoetherianSpace hZ S') (hf₁ :
    IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverSnd f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
          AlgebraicSpace.IsQuasiAffineHom t →
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
            (IntegralTransform.baseChangeKernel f₁ f₂ t K),
        ∀ x : Representative S', IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
          (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∀ x : Representative S', x.Represents p →
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
            (IntegralTransform.baseChangeKernel f₁ f₂ t K)] := by
  tfae_have 1 → 2 := fun h =>
    (isRelPerfOverSnd_baseChangeKernel_quasiAffine_and_fibres hZ
      f₁ f₂ hS' hf₁ hfl₁ hf₂ h).1
  tfae_have 2 → 3 := fun h x =>
    h _ x.hom (isNoetherianSpace_space hZ x)
      (AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1 x)
  tfae_have 3 → 4 := fun h _ _ x _ => h x
  tfae_have 4 → 5 := fun h p hp =>
    (Representative.exists_represents p).imp fun x hx => ⟨hx, h p hp x hx⟩
  tfae_have 5 → 1 := isRelPerfOverSnd_of_closedFibres
    hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hK
  tfae_have 1 ↔ 6 :=
    isRelPerfOverSnd_iff_exists_faithfullyFlat_baseChangeKernel hZ
      f₁ f₂ hS' hf₁ hfl₁ hf₂ hK.1.2
  tfae_finish

end Theorem

end FourierMukai.BaseChange
