/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.Adjoints.Basic
public import FourierMukai.Equivalence.DescentClosedFibres
public import FourierMukai.Statements.NonVacuity
public import FourierMukai.AlgebraicSpace.Conservative.NonVacuity
public import FourierMukai.Openness.CubeComposition
public import FourierMukai.AlgebraicSpace.Points.CommonRepresentative
public import FourierMukai.AlgebraicSpace.Points.DerivedFibreSupport
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback

/-!
# GL26 Theorem 10.13 and Theorem 1.6

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10,
**Theorem 10.13** (`thm:descent_ascent`), and its introductory form **Theorem 1.6**
(`introthm:descent_ascent`).

## Main results

* `fFOrEquivOn_dbCoh_iff_forall_quasiAffine`: items (1) ⇔ (2) (`thm:descent_ascent1`,
  `thm:descent_ascent2`).  (1) ⇒ (2) is Proposition 10.12, as in GL26;
  (2) ⇒ (1) is Proposition 10.11 (1) at `t = 𝟙 S'` (quasi-affine, flat and surjective).
* **`tfae_descentAscent`: Theorem 10.13**, as stated, and
  **`tfae_descentAscent_closedFibres`: Theorem 1.6**, for "fully faithful" and
  "an equivalence":
  * (1) ⇔ (2) as above;
  * (2) ⇒ (3): a representative `Spec k ⟶ S'` is quasi-affine (Stacks 09TF,
    `AlgebraicSpace.Representative.isQuasiAffineHom_hom`) and `Spec k` is Noetherian;
  * (3) ⇒ (1): Proposition 10.11 (2) (`descent_dbCoh_closedFibres`);
  * (3) ⇒ (4): every closed point has a representative of finite type
    (`FourierMukai.BaseChange.exists_representative_isFiniteTypeHom_of_isClosedPt`);
  * (4) ⇒ (3): `fFOrEquivOn_dbCoh_fibreTransform_of_point_eq`, Proposition 10.12 from `Spec k` to
    `Spec ℓ` and Proposition 10.11 (1) from `Spec ℓ` to `Spec k'`, as in GL26.

## Implementation notes

The proofs use [GL26, Proposition 3.12, (3) ⇒ (1)] (`Perfectness.perf_of_tensorPointBounded`);
Lemma 9.2 (`BaseChange.isIso_relativeDualBaseChange`), Corollary 9.4
(`BaseChange.dbCoh_obj_of_adjunction_transformOver`), Proposition 6.2
(`BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), Lemma 3.2
(`AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom`), Lemma 2.9
(`FourierMukai.AlgebraicSpace.supp_eq_derivedFibreSupport`) and the finite-type
representatives of closed points
(`FourierMukai.BaseChange.exists_representative_isFiniteTypeHom_of_isClosedPt`).

## References

* [GL26] Proposition 3.12, Theorems 1.6 and 10.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 09TF.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Equivalence

open FourierMukai.IntegralTransform

open FourierMukai.AlgebraicSpace FourierMukai.BaseChange FourierMukai.CategoricalPreliminaries
  FourierMukai.RelativelyPerfect

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Theorem 10.13** (`thm:descent_ascent`), **(1) ⇔ (2)**: in Setup 2.20, for
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i`, `Φ_K` is fully
faithful (`equiv = false`), resp. an equivalence (`equiv = true`), on `D^b_coh` iff `Φ_{L(t')^*K}`
is so for every quasi-affine `t : T ⟶ S'` with `T` Noetherian.  Corollary 9.4
(`BaseChange.dbCoh_obj_of_adjunction_transformOver`) is used by name, only for
equivalences.

Source statement: "Consider \Cref{setup:fm_cube_pullback}. Let $K\in D_{\operatorname{qc}}(Y_1
\times_{S} Y_2 )$ be pseudocoherent and relatively perfect over each $Y_i$. [...] (1) $\Phi_{K}$ is
fully faithful (resp. an equivalence) on $D^b_{coh}$; (2) $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is
fully faithful (resp. an equivalence) on $D^b_{coh}$ for any quasi-affine morphism $t$." These are
items (1) and (2) of the theorem. -/
@[paper GL26 "thm:descent_ascent" "(1) ⇔ (2)"]
theorem fFOrEquivOn_dbCoh_iff_forall_quasiAffine
    (hS' : IsNoetherianSpace
        S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool) :
    FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) ↔
      ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
        AlgebraicSpace.IsQuasiAffineHom t → FFOrEquivOn equiv (DbCoh _) (DbCoh _)
          (IntegralTransform.fibreTransform f₁ f₂ t K) :=
  ⟨fun h _ t hT ht ↦ ascent_dbCoh_quasiAffine
      f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ ht K hKq hKpc h1 h2 equiv h,
    fun h ↦ descent_dbCoh_quasiAffine_faithfullyFlat
      f₁ f₂ (𝟙 S') hS' hS' hf₁ hfl₁ hf₂ hfl₂
      (isQuasiAffineHom_id S') (AlgebraicSpace.isFlatHom_id S') (AlgebraicSpace.isSurjective_id S')
        K hKq
      hKpc h1 h2 equiv (h S' (𝟙 S') hS' (isQuasiAffineHom_id S'))⟩

/-- **Change of field for the fibre transform**: in Setup 2.20, for `K` pseudo-coherent and
relatively perfect over each `Y_i`, a representative `x : Spec k ⟶ S'` and a morphism `b : Spec ℓ ⟶
Spec k` of field spectra, `Φ_{L(x')^*K}` is fully faithful (resp. an equivalence) on `D^b_coh` iff
its base change along `b` is.  It ascends along `b` by Proposition 10.12 (`prop:ascending`) and
descends along the affine faithfully flat `b` by Proposition 10.11 (1) (`prop:descent`). -/
theorem fFOrEquivOn_dbCoh_fibreTransform_fieldMap_iff (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool)
    {x r : Representative S'} (b : r.siteObject B S hS S'.1 ⟶ x.siteObject B S hS S'.1) :
    FFOrEquivOn equiv (DbCoh _) (DbCoh _)
        (IntegralTransform.fibreTransform (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
          (AlgebraicSpace.fieldMap b) (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)) ↔
      FFOrEquivOn equiv (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K) := by
  have hx := isNoetherianSpace_space x
  have hr := isNoetherianSpace_space r
  have hxqa := AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1 x
  have hflx₁ : IsFlatHom (pullback.snd f₁ x.hom) :=
    IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ x.hom) hfl₁
  have hflx₂ : IsFlatHom (pullback.snd f₂ x.hom) :=
    IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₂ x.hom) hfl₂
  -- the kernel `L(x')^*K` over `Spec k`
  have hKx₁ := isRelPerfOverFst_baseChangeKernel f₁ f₂ x.hom hS' hx hf₁ hf₂ hfl₂ hxqa h1
  have hKx₂ := isRelPerfOverSnd_baseChangeKernel f₁ f₂ x.hom hS' hx hf₁ hfl₁ hf₂ hxqa h2
  have hKxq := AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS
    (cubeMap f₁ f₂ x.hom) K hKq
  have hKxpc := AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback
    (cubeMap f₁ f₂ x.hom) K hKpc
  have hbqa := AlgebraicSpace.isQuasiAffineHom_fieldMap b
  rw [IntegralTransform.fibreTransform_eq f₁ f₂ x.hom]
  exact ⟨descent_dbCoh_quasiAffine_faithfullyFlat (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
      (AlgebraicSpace.fieldMap b) hx hr (isProperHom_snd hf₁) hflx₁ (isProperHom_snd hf₂) hflx₂ hbqa
      (AlgebraicSpace.isFlatHom_fieldMap b) (AlgebraicSpace.isSurjective_fieldMap b) _ hKxq hKxpc
      hKx₁ hKx₂ equiv,
    ascent_dbCoh_quasiAffine (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
      (AlgebraicSpace.fieldMap b) hx hr (isProperHom_snd hf₁) hflx₁ (isProperHom_snd hf₂) hflx₂ hbqa
      (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K) hKxq hKxpc hKx₁ hKx₂ equiv⟩

/-- **Theorem 10.13** (`thm:descent_ascent`), **the step (4) ⇒ (3)**: in Setup 2.20, for
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i` and two
representatives `t : Spec k ⟶ S'`, `h : Spec k' ⟶ S'` of one point of `|S'|`, if `Φ_{L(t')^*K}` is
fully faithful (resp. an equivalence) on `D^b_coh`, so is `Φ_{L(h')^*K}`.  Proof: choose a
field `ℓ` with `b : Spec ℓ ⟶ Spec k`, `a : Spec ℓ ⟶ Spec k'` and `t ∘ b = h ∘ a`
(`AlgebraicSpace.exists_common_representative`); ascend from `Spec k` to `Spec ℓ` along `b` by
Proposition 10.12 (`prop:ascending`); identify the base change along `t` and then `b` with the
base change along `h ∘ a` (`Openness.fFOrEquivOn_dbCoh_fibreTransform_comp_iff`); descend from
`Spec ℓ` to `Spec k'` along the affine faithfully flat `a` by Proposition 10.11 (1)
(`prop:descent`).  Corollary 9.4
(`BaseChange.dbCoh_obj_of_adjunction_transformOver`) is used only for
"an equivalence". -/
theorem fFOrEquivOn_dbCoh_fibreTransform_of_point_eq
    (hS' : IsNoetherianSpace
        S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool)
    (x y : Representative S') (hxy : x.point = y.point)
    (h : FFOrEquivOn equiv (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)) :
    FFOrEquivOn equiv (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ y.hom K) := by
  obtain ⟨r, b, a, hb, ha⟩ := AlgebraicSpace.exists_common_representative x y hxy
  -- ascent along `b`, `t ∘ b = h ∘ a`, and descent along `a`
  rw [← fFOrEquivOn_dbCoh_fibreTransform_fieldMap_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2
      equiv b, Openness.fFOrEquivOn_dbCoh_fibreTransform_comp_iff] at h
  rw [← fFOrEquivOn_dbCoh_fibreTransform_fieldMap_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2
      equiv a, Openness.fFOrEquivOn_dbCoh_fibreTransform_comp_iff]
  exact (Openness.fFOrEquivOn_fibreTransform_congr f₁ f₂ (hb.trans ha.symm) equiv
    (fun X ↦ DbCoh X) K).1 h

/-- **Theorem 10.13** (`thm:descent_ascent`).  In Setup 2.20, let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be
pseudocoherent and relatively perfect over each `Y_i`.  The following are equivalent, for "fully
faithful" (`equiv = false`) and for "an equivalence" (`equiv = true`):
1. `Φ_K` is fully faithful (resp. an equivalence) on `D^b_coh`;
2. `Φ_{L(t')^*K}` is so on `D^b_coh` for every quasi-affine morphism `t : T ⟶ S'` from a
   Noetherian algebraic space;
3. `Φ_{L(t')^*K}` is so on `D^b_coh` for every `t : Spec k ⟶ S'` of finite type representing
   a closed point of `|S'|`;
4. every closed point `p ∈ |S'|` has a representative `t : Spec k ⟶ S'` with `Φ_{L(t')^*K}`
   so on `D^b_coh`.

`Φ_K` itself is `fibreTransform` along `𝟙 S'` up to the canonical identification of
`Y_i ×_{S'} S'` with `Y_i`; item 1 is stated for `transformOver f₁ f₂ K` directly.  Corollary 9.4
(`BaseChange.dbCoh_obj_of_adjunction_transformOver`) and
`FourierMukai.BaseChange.exists_representative_isFiniteTypeHom_of_isClosedPt` are used by
name.

Source statement: "Consider \Cref{setup:fm_cube_pullback}.  Let
$K\in D_{qc}(Y_1 \times_{S} Y_2)$ be pseudocoherent and relatively perfect over each $Y_i$.  Then
the following are equivalent: (1) $\Phi_{K}$ is fully faithful (resp. an equivalence) on
$D^b_{coh}$; (2) $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is fully faithful (resp. an equivalence) on
$D^b_{coh}$ for any quasi-affine morphism $t$; (3) $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is fully
faithful (resp. an equivalence) on $D^b_{coh}$ for every $t\colon \operatorname{Spec}(k)\to S$ of
finite type that represents any closed point $p\in |S|$; (4) for any closed point $p\in |S|$ there
exists a representative $t\colon \operatorname{Spec}(k)\to S$ of $p$ such that
$\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is fully faithful (resp. an equivalence) on $D^b_{coh}$." -/
@[paper GL26 "thm:descent_ascent"]
theorem tfae_descentAscent (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (pullback f₁ f₂)) (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool) :
    List.TFAE
      [FFOrEquivOn equiv (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K),
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
          AlgebraicSpace.IsQuasiAffineHom t →
          FFOrEquivOn equiv (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ t K),
        ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
          FFOrEquivOn equiv (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          FFOrEquivOn equiv (DbCoh _) (DbCoh _)
            (IntegralTransform.fibreTransform f₁ f₂ x.hom K)] := by
  tfae_have 1 ↔ 2 := fFOrEquivOn_dbCoh_iff_forall_quasiAffine
    f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq
    hKpc h1 h2 equiv
  tfae_have 2 → 3 := fun h x _ _ ↦ h x.space x.hom (isNoetherianSpace_space x)
    (AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1 x)
  tfae_have 3 → 1 := descent_dbCoh_closedFibres
    f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc h1
    h2 equiv
  tfae_have 3 → 4 := fun h p hp ↦ by
    obtain ⟨x, hx, hxft⟩ :=
      (FourierMukai.BaseChange.exists_representative_isFiniteTypeHom_of_isClosedPt B S hS)
      hS' p hp
    exact ⟨x, hx, h x (by rw [hx]; exact hp) hxft⟩
  tfae_have 4 → 3 := fun h x hx _ ↦ by
    obtain ⟨y, hy, hyf⟩ := h x.point hx
    exact fFOrEquivOn_dbCoh_fibreTransform_of_point_eq
      f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2
      equiv y x hy hyf
  tfae_finish

/-- **Theorem 1.6** (`introthm:descent_ascent`; = Theorem 10.13 without its item (2)).  Let `S'`
be a Noetherian algebraic space, `f_i : Y_i ⟶ S'` proper flat, and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`
relatively perfect over each `Y_i`.  The following are equivalent (for "fully faithful" and for
"an equivalence"): (1) `Φ_K` is so on `D^b_coh`; (2) `Φ_{L(t')^*K}` is so on `D^b_coh` for every
finite type `t : Spec k ⟶ S'` representing a closed point; (3) every closed point has a
representative `t` with `Φ_{L(t')^*K}` so on `D^b_coh`.  From `tfae_descentAscent`.

Source statement: "Let $S$ be a Noetherian algebraic space.  Consider proper flat morphisms of
algebraic spaces $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$.  Suppose
$K\in D^b_{coh}(Y_1 \times_{S} Y_2)$ is relatively perfect over each $Y_i$.  Then the following
are equivalent: (1) $\Phi_{K}$ is fully faithful (resp. an equivalence) on $D^b_{coh}$;
(2) $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is fully faithful (resp. an equivalence) on $D^b_{coh}$
for every $t\colon \operatorname{Spec}(k)\to S$ of finite type that represents any closed point
$p\in |S|$; (3) for any closed point $p\in |S|$ there exists a representative
$t\colon \operatorname{Spec}(k)\to S$ of $p$ such that $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is
fully faithful (resp. an equivalence) on $D^b_{coh}$." -/
@[paper GL26 "introthm:descent_ascent"]
theorem tfae_descentAscent_closedFibres (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (pullback f₁ f₂)) (hK : DbCoh _ K) (h1 : IsRelPerfOverFst f₁ f₂ K)
    (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool) :
    List.TFAE
      [FFOrEquivOn equiv (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K),
        ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
          FFOrEquivOn equiv (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          FFOrEquivOn equiv (DbCoh _) (DbCoh _)
            (IntegralTransform.fibreTransform f₁ f₂ x.hom K)] := by
  have h := tfae_descentAscent f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hK.dqc hK.isPseudoCoherent h1 h2 equiv
  tfae_have 1 ↔ 2 := h.out 1 3
  tfae_have 1 ↔ 3 := h.out 1 4
  tfae_finish

end FourierMukai.Equivalence
