/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.Duality.SerreFunctorGorenstein
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.SerreFunctor
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Basic
public import TriangulatedCategories.Basic

/-!
# Gorensteinness of Fourier–Mukai partners

Let `f₁ : Y₁ ⟶ S'` and `f₂ : Y₂ ⟶ S'` be proper flat morphisms of Noetherian algebraic spaces.  If
`Y₁` and `Y₂` are Fourier–Mukai `S'`-partners, then `f₁` is Gorenstein if and only if `f₂` is.

## Main results

* `DCAG.Invariance.isGorenstein_iff_of_isEquivalenceOn`: [GL26b, Theorem 1.3]
  (`thm:gorensteinness`).

## References

* [GL26b, Theorem 1.3, Lemmas 4.4 and 4.6]
* [GL26, Remarks 2.7 and 2.27, Lemma 10.9]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

namespace DCAG.Invariance

open DCAG.IntegralTransform

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
  {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- If `Perf(Y₁)` has an `f₁`-Serre functor and `Φ_K` restricts to an equivalence
`D^b_coh(Y₁) ≌ D^b_coh(Y₂)`, for `f₁` and `f₂` proper over a Noetherian `S'` and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`, then `Perf(Y₂)` has an `f₂`-Serre functor (`partnersSerreFunctor`). -/
theorem nonempty_serreFunctor_of_isEquivalenceOn (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K)
    (h : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K))
    (h₁ : Nonempty (Duality.SerreFunctor f₁)) : Nonempty (Duality.SerreFunctor f₂) := by
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hW := BaseChange.isNoetherianSpace_of_isProperHom _ hY₂
    (BaseChange.isProperHom_snd (f₂ := f₂) hf₁)
  exact h₁.map (partnersSerreFunctor hS' hf₁ hf₂ hK h (coheratorAdj _ hW.1 hW.2.1))

/-- If `Φ_K` restricts to an equivalence `D_qc(Y₁) ≌ D_qc(Y₂)`, for `f₁` and `f₂` proper over a
Noetherian `S'` and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`, then it restricts to an equivalence
`D^b_coh(Y₁) ≌ D^b_coh(Y₂)` ([GL26, Remark 2.6, (1) ⇒ (3)], from Remark 2.7 and Lemma 10.9). -/
theorem isEquivalenceOn_dbCoh_of_dqc (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K)
    (h : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)) :
    IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) := by
  have hY₁ := BaseChange.isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hW := BaseChange.isNoetherianSpace_of_isProperHom _ hY₂
    (BaseChange.isProperHom_snd (f₂ := f₂) hf₁)
  obtain ⟨h₁, h₂⟩ := isRelPerfOver_of_isEquivalenceOn f₁ f₂ hS' hY₁ hY₂ hf₁ hf₂ K
    (BaseChange.dminusCoh_of_isPseudoCoherent hW hK.dqc hK.isPseudoCoherent) (.inl h)
  have htfae := Equivalence.tfae_fFOrEquivOn_dqc_dbCoh_perf f₁ f₂ hS' hY₁ hY₂ hf₁ hf₂ K hK
    h₁ h₂ true
  simp only [fFOrEquivOn_true] at htfae
  exact (htfae.out 1 2).1 h

/-- **Theorem 1.3** (`thm:gorensteinness`).  Let `f_i : Y_i ⟶ S'` be proper flat morphisms of
Noetherian algebraic spaces and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` a kernel whose integral transform
restricts to an equivalence `D^b_coh(Y₁) ≌ D^b_coh(Y₂)`.  Then `f₁` is Gorenstein if and only if
`f₂` is Gorenstein.

Source statement: Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic spaces.
Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $S$-partners given by a kernel
$E\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$.  Then $f_1$ is Gorenstein if, and only if, $f_2$
is Gorenstein.

Gorenstein morphisms are AxiomMath's `Space.IsGorenstein`.  The proof uses Lemma 4.4
(`Duality.nonempty_serreFunctor_iff_isGorenstein`), the `f₂`-Serre functor
`Φ_E ∘ 𝕊₁ ∘ Φ_{𝐑𝓗om(E, p₂^! 𝒪_{Y₂})}` (`partnersSerreFunctor`) and the symmetry of partnership
([GL26, Remark 2.27]).  The spaces `Y_i` are Noetherian because they are proper over `S'`. -/
@[paper GL26b "thm:gorensteinness"]
theorem isGorenstein_iff_of_isEquivalenceOn (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (h : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E)) :
    Space.IsGorenstein B S hS f₁.hom ↔ Space.IsGorenstein B S hS f₂.hom := by
  have hp : Openness.AreFourierMukaiPartners f₁ f₂ :=
    Openness.areFourierMukaiPartners_iff.2 ⟨E, hE,
      (isEquivalenceOn_dqc_and_perf f₁ f₂ hS' hf₁ hf₂ hE h).2.1⟩
  obtain ⟨E', hE', h'⟩ := Openness.areFourierMukaiPartners_iff.1 (hp.symm hS' hf₁ hf₂)
  rw [← Duality.nonempty_serreFunctor_iff_isGorenstein hS' hf₁ hfl₁,
    ← Duality.nonempty_serreFunctor_iff_isGorenstein hS' hf₂ hfl₂]
  exact ⟨nonempty_serreFunctor_of_isEquivalenceOn hS' hf₁ hf₂ hE h,
    nonempty_serreFunctor_of_isEquivalenceOn hS' hf₂ hf₁ hE'
      (isEquivalenceOn_dbCoh_of_dqc hS' hf₂ hf₁ hE' h')⟩

end DCAG.Invariance
