/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.CohenMacaulay.FlatFibres
import FourierMukai.Invariance.Fibres

/-!
# Total spaces of Fourier–Mukai partners over a Noetherian base

Proper flat algebraic spaces over a Noetherian algebraic space that are Fourier–Mukai partners have
the same Krull dimension, and one is Cohen–Macaulay if and only if the other is: both are read on
the fibres over the residue fields of the points of an étale chart of the base.

## Main results

* `FourierMukai.Invariance.dimension_eq_of_isProperHom_of_isFlatHom`: [Lan26k, Corollary 1.4 (4)].
* `FourierMukai.Invariance.isCohenMacaulay_iff_of_isProperHom_of_isFlatHom`:
  [Lan26k, Corollary 1.4 (5)].

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Corollary 1.4.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries
  FourierMukai.IntegralTransform

universe u

namespace FourierMukai.Invariance

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- **Corollary 1.4** (`cor:intro_relative`), (4): the Krull dimension of the total spaces of
Fourier–Mukai partners.

Source statement: "Let $S$ be a Noetherian algebraic space and $d\geq0$. Suppose
$f_i\colon Y_i\to S$ are proper flat morphisms of algebraic spaces. Assume that $Y_1$ and $Y_2$ are
Fourier–Mukai $S$-partners. [...] (4) $\dim Y_1=\dim Y_2$". -/
@[paper Lan26k "cor:intro_relative" "(4)"]
theorem dimension_eq_of_isProperHom_of_isFlatHom (hZ : B.Contains (⊤_ Scheme.{u}))
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (hΦ : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E)) :
    dimension B S hS Y₁.1 Y₁.2 = dimension B S hS Y₂.1 Y₂.2 := by
  have hY₁ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  obtain ⟨V, b, hbs, hb⟩ := S'.2.exists_atlas
  have hbs' := (surjective_iff_surjective_pointsMap B S hS S'.1 S'.2 V b).1 hbs
  rw [dimension_eq_iSup_add_dimension_fibre hfl₁ hS'.2.2 hY₁.2.2 hb hbs',
    dimension_eq_iSup_add_dimension_fibre hfl₂ hS'.2.2 hY₂.2.2 hb hbs']
  exact iSup_congr fun v ↦ by
    rw [dimension_fibre_eq hZ hS' hf₁ hfl₁ hf₂ hfl₂ hE hΦ (chartPointRepresentative b v)]

/-- **Corollary 1.4** (`cor:intro_relative`), (5): Cohen–Macaulayness of the total spaces of
Fourier–Mukai partners.

Source statement: "Let $S$ be a Noetherian algebraic space and $d\geq0$. Suppose
$f_i\colon Y_i\to S$ are proper flat morphisms of algebraic spaces. Assume that $Y_1$ and $Y_2$ are
Fourier–Mukai $S$-partners. [...] (5) $Y_1$ is Cohen–Macaulay if, and only if, $Y_2$ is
Cohen–Macaulay." -/
@[paper Lan26k "cor:intro_relative" "(5)"]
theorem isCohenMacaulay_iff_of_isProperHom_of_isFlatHom (hZ : B.Contains (⊤_ Scheme.{u}))
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (hΦ : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E)) :
    AlgebraicSpace.IsCohenMacaulay Y₁ ↔ AlgebraicSpace.IsCohenMacaulay Y₂ := by
  have hY₁ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hF {Y : AlgebraicSpaces B S hS} {f : Y ⟶ S'} (hf : IsProperHom f) (s : Representative S') :
      HasEtaleLocalProperty B S hS (pullback f s.hom).1
        (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) :=
    (isNoetherianSpace_of_isProperHom_fieldSpace (hk := s.contained) (σ := s.toBase) hZ
      (BaseChange.isProperHom_snd (f₂ := s.hom) hf)).2.2
  obtain ⟨V, b, hbs, hb⟩ := S'.2.exists_atlas
  have hbs' := (surjective_iff_surjective_pointsMap B S hS S'.1 S'.2 V b).1 hbs
  rw [isCohenMacaulay_iff_forall_fibre hfl₁ hY₁.2.2 hb hbs' (hF hf₁),
    isCohenMacaulay_iff_forall_fibre hfl₂ hY₂.2.2 hb hbs' (hF hf₂)]
  refine forall_congr' fun v ↦ ?_
  let s := chartPointRepresentative b v
  rw [nonempty_pts_iff_of_isEquivalenceOn
      (dbCoh_baseChangeKernel_and_isEquivalenceOn_transformOver hZ hS' hf₁ hfl₁ hf₂ hfl₂ hE hΦ s).2,
    (isCohenMacaulay_fibre_iff hZ hS' hf₁ hfl₁ hf₂ hfl₂ hE hΦ s).1]

end FourierMukai.Invariance
