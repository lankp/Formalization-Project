/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Duality.TorLocus.CompactificationSquares
public import FourierMukai.Duality.TorLocus.EtaleLocallyProjective
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.PerfectComposition

/-!
# Base change over a chart with two compactifications

Let `W = X ×_Z Y` be a cartesian square of Noetherian algebraic spaces with `v : Y ⟶ Z` flat and
`g : X ⟶ Z` proper, and let `α : V ⟶ X` be étale and surjective.  Suppose that `V` has open
immersions into `X₂`, over `X`, and into `X₁`, over `Z`, with `q' : X₂ ⟶ X` and `q : X₁ ⟶ Z` proper
and projective over étale covers, and that there is a proper `g' : X₂ ⟶ X₁` over `g` which is the
identity on `V`, with `V = g'⁻¹(V)`.  Then the base change map `Lu^*g^× ⟶ f^×Lv^*` is an isomorphism
over every open subspace of `W` on which `f : W ⟶ Y` has finite Tor-dimension, and the functors
respect coproducts there.  This is the proof of [Nee23, Theorem 6.10] from the compactifications.

## Main results

* `exists_compactifiedChart_squares`: the squares obtained by base change along `v`;
* `baseChange_of_squares`: the two conclusions on the chart;
* `baseChange_of_compactifiedChart`: the two conclusions over an open subspace of `W`.

## Implementation notes

[Nee23, Proposition 6.8] (`IsEtaleLocallyProjective.baseChange`) applies to the squares of `q` and
of `q'` and to the trivial square of the base change of `q'`; the rest is the diagram argument of
`FourierMukai/Duality/TorLocus/CompactificationSquares.lean`.

## References

* [Nee23, Theorem 6.10]

## Tags

Grothendieck duality, base change, coproducts, compactification, finite Tor-dimension
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The composite of an étale morphism and a morphism of finite Tor-dimension, locally of finite
type to a Noetherian algebraic space, has finite Tor-dimension. -/
theorem hasFiniteTorDimension_comp_of_isEtale {U V Y : AlgebraicSpaces B S hS} (s : U ⟶ V)
    (k : V ⟶ Y) (hs : Space.IsEtale B S hS s.hom) (hYN :
      Space.IsNoetherian B S hS B.contains_terminal Y.1)
    (hkf : IsLocallyOfFiniteType B S hS k.hom) (hk : HasFiniteTorDimension k) :
    HasFiniteTorDimension (s ≫ k) :=
  hasFiniteTorDimension_of_isPerfect _ (isPerfect_comp B S hS
    (perfect_isEtaleLocalOnSourceAndTarget inferInstance) U.2 V.2 Y.2 _ _
    (isPerfect_of_isFlat_of_isLocallyOfFinitePresentation s (isFlat_of_isEtale B S hS hs)
      (isLocallyOfFinitePresentation_of_isEtale B S hS hs))
    (isPerfect_of_hasFiniteTorDimension k hYN hkf hk))

variable {V W₀ W X Y Z X₂ X₁ : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z}
  {v : Y ⟶ Z} {g' : X₂ ⟶ X₁} {q : X₁ ⟶ Z} {q' : X₂ ⟶ X} {i₀ : V ⟶ X₂}
  (sq : IsPullback u f g v) (hg : IsQcqsHom g) (hgp : Space.IsProper B S hS g.hom)
  (hZN : Space.IsNoetherian B S hS B.contains_terminal Z.1)
  (hYN : Space.IsNoetherian B S hS B.contains_terminal Y.1)
  (hvf : Space.IsFlat B S hS v.hom) (ι : W₀ ⟶ W) (hι : Space.IsOpenImmersion B S hS ι.hom)
  (hιf : HasFiniteTorDimension (ι ≫ f))
  (hc : g' ≫ q = q' ≫ g) (sqV : IsPullback i₀ (𝟙 V) g' (i₀ ≫ g'))
  (hi₀ : Space.IsOpenImmersion B S hS i₀.hom) (hi₁ : Space.IsOpenImmersion B S hS (i₀ ≫ g').hom)
  (hα : Space.IsEtale B S hS (i₀ ≫ q').hom) (hαs : IsSurjective B S hS (i₀ ≫ q').hom)
  (hg'p : Space.IsProper B S hS g'.hom) (hqp : Space.IsProper B S hS q.hom)
  (hq'p : Space.IsProper B S hS q'.hom) (hq : IsEtaleLocallyProjective q)
  (hq' : IsEtaleLocallyProjective q')

include sq hc sqV hi₀ hi₁ hα hαs hι in
/-- **The base change of a chart with its compactifications** ([Nee23, proof of Theorem 6.10]): the
base change along `v` of `g' : X₂ ⟶ X₁`, over `f : W ⟶ Y`, with the squares (1) to (4) of that
proof, restricted to the part `U` of the chart over an open subspace `ι : W₀ ⟶ W`.  Then `U` is an
open subspace of `W₂` and of `W₁`, and is étale and surjective over `W₀`. -/
theorem exists_compactifiedChart_squares :
    ∃ (U W₂ W₁ : AlgebraicSpaces B S hS) (r : U ⟶ W₂) (s : U ⟶ W₀) (u₂ : W₂ ⟶ X₂) (u₁ : W₁ ⟶ X₁)
      (f' : W₂ ⟶ W₁) (p : W₁ ⟶ Y) (p' : W₂ ⟶ W),
      (IsPullback u₂ p' q' u ∧ IsPullback u₂ f' g' u₁ ∧ IsPullback u₁ p q v ∧ f' ≫ p = p' ≫ f ∧
        IsPullback r (𝟙 U) f' (r ≫ f')) ∧ s ≫ ι = r ≫ p' ∧
      Space.IsOpenImmersion B S hS r.hom ∧ Space.IsOpenImmersion B S hS (r ≫ f').hom ∧
        Space.IsEtale B S hS s.hom ∧ IsSurjective B S hS s.hom := by
  obtain ⟨W₂, W₁, V', u₂, u₁, f', p, p', i, b, sq₁, sq₃, sq₄, hc', sqb, sq₂⟩ :=
    IsPullback.exists_cube_of_factorizations sq hc sqV
  have hi : Space.IsOpenImmersion B S hS i.hom := isOpenImmersion_of_isPullback B S hS sqb hi₀
  have hif : Space.IsOpenImmersion B S hS (i ≫ f').hom :=
    isOpenImmersion_of_isPullback B S hS (sqb.paste_vert sq₃) hi₁
  have sqα := sqb.paste_vert sq₁
  have hip : Space.IsEtale B S hS (i ≫ p').hom :=
    isEtale_of_isPullback_of_isAlgebraicSpace B S hS (AlgebraicSpaces.isPullback_hom B S hS
      sqα.flip) V'.2 W.2 V.2 X.2 hα
  have hips : IsSurjective B S hS (i ≫ p').hom := isSurjective_of_isPullback B S hS sqα hαs
  have sqσ := IsPullback.of_hasPullback ι (i ≫ p')
  let σ := pullback.snd ι (i ≫ p')
  have hσ : Space.IsOpenImmersion B S hS σ.hom := isOpenImmersion_of_isPullback B S hS sqσ hι
  have hσ₂ : IsPullback σ (𝟙 _) (𝟙 _) σ := IsPullback.of_vert_isIso ⟨by simp⟩
  have hs : Space.IsEtale B S hS (pullback.fst ι (i ≫ p')).hom :=
    isEtale_of_isPullback_of_isAlgebraicSpace B S hS (AlgebraicSpaces.isPullback_hom B S hS sqσ)
      (pullback ι (i ≫ p')).2 W₀.2 V'.2 W.2 hip
  refine ⟨_, W₂, W₁, σ ≫ i, pullback.fst ι (i ≫ p'), u₂, u₁, f', p, p',
    ⟨sq₁, sq₃, sq₄, hc', ?_⟩, sqσ.w.trans (Category.assoc _ _ _).symm,
    isOpenImmersion_comp B S hS _ _ hσ hi, ?_, hs, isSurjective_of_isPullback B S hS sqσ.flip hips⟩
  · rw [Category.assoc]
    exact hσ₂.paste_horiz sq₂
  · rw [Category.assoc]
    exact isOpenImmersion_comp B S hS _ _ hσ hif

include hgp hZN hc hg'p hqp hq'p hq hq' in
/-- **The two conclusions of [Nee23, Theorem 6.10] on the chart**: let `U` be an open subspace of
`W₂` and of `W₁` which is flat over `W` and on which `f` has finite Tor-dimension.  Then `L(p' ∘
r)^*` inverts the base change map `Lu^*g^× ⟶ f^×Lv^*`, and `L(p' ∘ r)^*Lu^*g^×` respects coproducts.
-/
theorem baseChange_of_squares {U W₂ W₁ : AlgebraicSpaces B S hS} {r : U ⟶ W₂} {u₂ : W₂ ⟶ X₂}
    {u₁ : W₁ ⟶ X₁} {f' : W₂ ⟶ W₁} {p : W₁ ⟶ Y} {p' : W₂ ⟶ W} (sq₁ : IsPullback u₂ p' q' u)
    (sq₃ : IsPullback u₂ f' g' u₁) (sq₄ : IsPullback u₁ p q v) (hc' : f' ≫ p = p' ≫ f)
    (sq₂ : IsPullback r (𝟙 U) f' (r ≫ f')) (hr : Space.IsOpenImmersion B S hS r.hom)
    (hrf' : Space.IsOpenImmersion B S hS (r ≫ f').hom)
    (hrp : Space.IsFlat B S hS (r ≫ p').hom) (hrf : HasFiniteTorDimension ((r ≫ p') ≫ f)) :
    (∀ E, IsIso ((pullQc (r ≫ p')).map ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E))) ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
        ((upperTimes g hg ⋙ pullQc u) ⋙ pullQc (r ≫ p')) := by
  have hPB := isProper_isStableUnderBaseChange B S hS
  have hp'p := hPB.of_isPullback sq₁ hq'p
  have hXN := BaseChange.isNoetherianSpace_of_isProperHom g hZN hgp
  have hWN := BaseChange.isNoetherianSpace_of_isProperHom f hYN (hPB.of_isPullback sq hgp)
  have hX₁N := BaseChange.isNoetherianSpace_of_isProperHom q hZN hqp
  have hW₁N := BaseChange.isNoetherianSpace_of_isProperHom p hYN (hPB.of_isPullback sq₄ hqp)
  have hX₂N := BaseChange.isNoetherianSpace_of_isProperHom q' hXN hq'p
  have hW₂N := BaseChange.isNoetherianSpace_of_isProperHom p' hWN hp'p
  have hUN := isNoetherian_of_isOpenImmersion_of_isPullback sq₁ hq'p hWN hr
  have hq₀ := isQcqsHom_of_qcqs q hX₁N.1 hX₁N.2.1 hZN.2.1
  have hq'₀ := isQcqsHom_of_qcqs q' hX₂N.1 hX₂N.2.1 hXN.2.1
  have hg'₀ := isQcqsHom_of_qcqs g' hX₂N.1 hX₂N.2.1 hX₁N.2.1
  have hf'₀ := isQcqsHom_of_qcqs f' hW₂N.1 hW₂N.2.1 hW₁N.2.1
  have hp'₀ := isQcqsHom_of_qcqs p' hW₂N.1 hW₂N.2.1 hWN.2.1
  have huf := (isFlat_isStableUnderBaseChange B S hS).of_isPullback sq.flip hvf
  have hu₁f := (isFlat_isStableUnderBaseChange B S hS).of_isPullback sq₄.flip hvf
  have hrp' := HasFiniteTorDimension.of_isFlat hrp
  have h₄ := hq.baseChange sq₄ hq₀ hqp hZN hYN hvf hrf' (by
    rwa [Category.assoc, hc', ← Category.assoc])
  have h₁ := hq'.baseChange sq₁ hq'₀ hq'p hXN hWN huf hr hrp'
  have hK := (hq'.of_isPullback sq₁ hXN hWN).isZero_pullQc_upperTimes_iff hp'₀ hp'p hWN hr hrp'
  have hrf₂ := isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hrf')
  exact ⟨isIso_pullQc_comp_map_upperTimesBaseChange_app sq sq₁ sq₃ sq₄ sq₂ hc hc' hg'p hqp hZN hYN
      hUN hvf hrf₂ hg hg'₀ hq₀ hq'₀ hf'₀ hp'₀ huf hu₁f hWN hW₁N h₁.1 h₄.1 hK,
    fun J ↦ preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_comp sq₁ sq₃ sq₂ hc hg'p hqp hZN
      hUN hrf₂ hg hg'₀ hq₀ hq'₀ hf'₀ hp'₀ huf hu₁f hWN hW₁N h₁.1 hK J (h₁.2.1 J) (h₄.2.1 J)⟩

include sq hgp hZN hYN hvf hι hιf hc sqV hi₀ hi₁ hα hαs hg'p hqp hq'p hq hq' in
/-- **[Nee23, Theorem 6.10] from the compactifications of a chart**: let `ι : W₀ ⟶ W` be an open
subspace on which `f` has finite Tor-dimension, and let `V ⟶ X` be an étale surjective morphism with
compactifications `X₂` over `X` and `X₁` over `Z` as in the module docstring.  For every morphism
`R ⟶ W` from a quasi-compact quasi-separated algebraic space which factors through `W₀`, its inverse
image inverts the base change map `Lu^*g^× ⟶ f^×Lv^*`, and its composite with `Lu^*g^×` respects
coproducts. -/
theorem baseChange_of_compactifiedChart {R : AlgebraicSpaces B S hS} (ρ : R ⟶ W₀)
    (hρ : IsQcqsHom ρ) :
    (∀ E, IsIso ((pullQc (ρ ≫ ι)).map ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E))) ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
        ((upperTimes g hg ⋙ pullQc u) ⋙ pullQc (ρ ≫ ι)) := by
  obtain ⟨U, W₂, W₁, r, s, u₂, u₁, f', p, p', ⟨sq₁, sq₃, sq₄, hc', sq₂⟩, hsr, hr, hrf', hs, hss⟩ :=
    exists_compactifiedChart_squares sq ι hι hc sqV hi₀ hi₁ hα hαs
  have hfp := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp
  have hWN := BaseChange.isNoetherianSpace_of_isProperHom f hYN hfp
  have hW₀N := isNoetherian_of_isOpenImmersion_of_isPullback sq hgp hYN hι
  have hιe := isEtale_of_isOpenImmersion B S hS hι
  have hιft := isLocallyOfFiniteType_comp B S hS W₀.2 W.2 Y.2 ι.hom f.hom
    (isLocallyOfFiniteType_of_isEtale' B S hS _ hιe) hfp.2.1.1
  have h := baseChange_of_squares sq hg hgp hZN hYN hvf hc hg'p hqp hq'p hq hq' sq₁ sq₃ sq₄ hc' sq₂
    hr hrf' (by rw [← hsr]; exact isFlat_of_isEtale B S hS (isEtale_comp B S hS hs hιe))
    (by
      rw [← hsr, Category.assoc]
      exact hasFiniteTorDimension_comp_of_isEtale s (ι ≫ f) hs hYN hιft hιf)
  rw [← hsr] at h
  have hUN := isNoetherian_of_isOpenImmersion_of_isPullback sq₁ hq'p hWN hr
  have hsq := isQcqsHom_of_qcqs s hUN.1 hUN.2.1 hW₀N.2.1
  have hsf := isFlat_of_isEtale B S hS hs
  exact ⟨fun E ↦ isIso_pullQc_comp_map_of_isFlat_of_isSurjective s ι hsf hss ρ _ (h.1 E), fun J ↦
    preservesCoproducts_comp_pullQc_comp_of_isFlat_of_isSurjective s ι hsf hss hsq ρ hρ _ J (h.2 J)⟩

end FourierMukai.Duality
