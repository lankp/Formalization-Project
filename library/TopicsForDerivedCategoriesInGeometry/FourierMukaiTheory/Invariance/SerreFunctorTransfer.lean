/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.BifunctorEquivalence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.PushforwardSheafHom

/-!
# Transfer of relative Serre functors along integral transforms

Let `f₁ : Y₁ ⟶ Z` and `f₂ : Y₂ ⟶ Z` be morphisms of algebraic spaces and `K ∈ D_qc(Y₁ ×_Z Y₂)` a
kernel whose integral transform `Φ_K` is fully faithful on `D_qc` and restricts to an equivalence
`F : Perf(Y₁) ⥤ Perf(Y₂)` with quasi-inverse `G`.  If `𝕊₁` is an `f₁`-Serre functor, then
`𝕊₂ = F ∘ 𝕊₁ ∘ G` is an `f₂`-Serre functor.

## Main definitions

* `DCAG.Invariance.pushSheafHomSerreIso`:
  `Rf₁_* R𝓗om(Q, 𝕊₁(P)) ≅ Rf₂_* R𝓗om(Φ_K(Q), 𝕊₂(Φ_K(P)))`.
* `DCAG.Invariance.transferSerreFunctor`: the `f₂`-Serre functor `𝕊₂`.

## Implementation notes

`F` is `DCAG.Invariance.perfTransform`
(`TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Invariance/Defs.lean`).

## References

* [GL26b, Theorem 1.3 and Lemma 4.6]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
open DCAG.CategoricalPreliminaries

universe u

namespace DCAG.Invariance

open DCAG.AlgebraicSpace DCAG.IntegralTransform

open DCAG.Duality

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ Z) (f₂ : Y₂ ⟶ Z)
  {K : D B S hS (pullback f₁ f₂)} (hK : Dqc _ K)
  (hqc : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
  (hqs : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
  (hΦ : FullyFaithfulOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K))
  (hf₁qc : IsQuasiCompact B S hS f₁.hom) (hf₁qs : IsQuasiSeparated B S hS f₁.hom)
  (hf₂qc : IsQuasiCompact B S hS f₂.hom) (hf₂qs : IsQuasiSeparated B S hS f₂.hom)
  (hperf : ∀ P, Perf Y₁ P → Perf Y₂ ((transformOver f₁ f₂ K).obj P))

variable (𝕊₁ : SerreFunctor f₁) {G : (Perf Y₂).FullSubcategory ⥤ (Perf Y₁).FullSubcategory}
  (e : perfTransform f₁ f₂ hperf ⋙ G ≅ 𝟭 _)

/-- `𝕊₂(Φ_K(P)) ≅ Φ_K(𝕊₁(P))` for `𝕊₂ = Φ_K ∘ 𝕊₁ ∘ G` and `G` a quasi-inverse of `Φ_K`. -/
def transformSerreIso :
    perfTransform f₁ f₂ hperf ⋙ (G ⋙ 𝕊₁.equivalence.functor ⋙ perfTransform f₁ f₂ hperf) ≅
      𝕊₁.equivalence.functor ⋙ perfTransform f₁ f₂ hperf :=
  Functor.isoWhiskerRight e (𝕊₁.equivalence.functor ⋙ perfTransform f₁ f₂ hperf)

/-- `Rf₁_* R𝓗om(Q, 𝕊₁(P)) ≅ Rf₂_* R𝓗om(Φ_K(Q), 𝕊₂(Φ_K(P)))`, naturally in `P, Q ∈ Perf(Y₁)`, for
`𝕊₂ = Φ_K ∘ 𝕊₁ ∘ G` and `G` a quasi-inverse of `Φ_K` on perfect objects: `pushSheafHomIso` at `Q`
and `𝕊₁(P)`, followed by `Φ_K(𝕊₁(P)) ≅ 𝕊₂(Φ_K(P))`. -/
def pushSheafHomSerreIso :
    (Perf Y₁).ι.op ⋙ pushSheafHom f₁ ⋙
        (Functor.whiskeringLeft _ _ _).obj (𝕊₁.equivalence.functor ⋙ (Perf Y₁).ι) ≅
      (perfTransform f₁ f₂ hperf).op ⋙ ((Perf Y₂).ι.op ⋙ pushSheafHom f₂ ⋙
        (Functor.whiskeringLeft _ _ _).obj
          ((G ⋙ 𝕊₁.equivalence.functor ⋙ perfTransform f₁ f₂ hperf) ⋙ (Perf Y₂).ι)) ⋙
        (Functor.whiskeringLeft _ _ _).obj (perfTransform f₁ f₂ hperf) :=
  Functor.isoWhiskerRight (pushSheafHomIso f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs hperf)
      ((Functor.whiskeringLeft _ _ _).obj 𝕊₁.equivalence.functor) ≪≫
    Functor.isoWhiskerLeft (((Perf Y₁).ι ⋙ transformOver f₁ f₂ K).op ⋙ pushSheafHom f₂)
      ((Functor.whiskeringLeft _ _ _).mapIso
        (Functor.isoWhiskerRight (transformSerreIso f₁ f₂ hperf 𝕊₁ e).symm (Perf Y₂).ι))

/-- **Transfer of relative Serre functors**: if `𝕊₁` is an `f₁`-Serre functor and `Φ_K` restricts
to an equivalence `Perf(Y₁) ⥤ Perf(Y₂)` with quasi-inverse `G`, then `𝕊₂ = Φ_K ∘ 𝕊₁ ∘ G` is an
`f₂`-Serre functor. -/
def transferSerreFunctor [(perfTransform f₁ f₂ hperf).IsEquivalence] : SerreFunctor f₂ where
  equivalence :=
    have : (perfTransform f₁ f₂ hperf ⋙ G).IsEquivalence := Functor.isEquivalence_of_iso e.symm
    have : G.IsEquivalence := Functor.isEquivalence_of_comp_left (perfTransform f₁ f₂ hperf) G
    (G ⋙ 𝕊₁.equivalence.functor ⋙ perfTransform f₁ f₂ hperf).asEquivalence
  iso := Functor.isoOfIsoCompEquivalence (perfTransform f₁ f₂ hperf)
    ((dualPushSheafHomIso f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs hperf).symm ≪≫ 𝕊₁.iso ≪≫
      pushSheafHomSerreIso f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs hperf 𝕊₁ e)

end DCAG.Invariance
