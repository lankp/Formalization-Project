/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Invariance.CohenMacaulay

/-!
# Fourier–Mukai partners over a field

The main theorem of [Lan26k]: proper algebraic spaces over a field that are Fourier–Mukai partners
have the same Krull dimension, their connected components are Fourier–Mukai partners in pairs, and
one is Cohen–Macaulay (and equidimensional) if and only if the other is.

## Main results

* `FourierMukai.Invariance.dimension_eq_and_connectedComponents_and_isCohenMacaulay_iff`:
  [Lan26k, Theorem 1.2].

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Theorem 1.2.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries
  FourierMukai.IntegralTransform

universe u

namespace FourierMukai.Invariance

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {Y₁ Y₂ : AlgebraicSpaces B S hS}
  {f₁ : Y₁ ⟶ AlgebraicSpace.fieldSpace hS hk σ} {f₂ : Y₂ ⟶ AlgebraicSpace.fieldSpace hS hk σ}

/-- **Theorem 1.2** (`introthm:main`): invariants of proper algebraic spaces over a field under
Fourier–Mukai partnership.

Source statement: "Let $Y_1$ and $Y_2$ be proper algebraic spaces over a field $k$ which are
Fourier–Mukai partners. Then $\dim Y_1=\dim Y_2$. Moreover, there exists a bijection between the
connected components of $|Y_1|$ and $|Y_2|$ such that corresponding components are Fourier–Mukai
partners, have the same Krull dimension, and have the same set of depths at closed points.
Furthermore, $Y_1$ is Cohen–Macaulay if, and only if, $Y_2$ is Cohen–Macaulay. In fact, the same
holds for being Cohen–Macaulay and equidimensional."

A connected component is given by any open immersion whose image it is, for example
`FourierMukai.AlgebraicSpace.componentι`. -/
@[paper Lan26k "introthm:main"]
theorem dimension_eq_and_connectedComponents_and_isCohenMacaulay_iff
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (hΦ : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E)) :
    dimension B S hS Y₁.1 Y₁.2 = dimension B S hS Y₂.1 Y₂.2 ∧
    (∃ e : ConnectedComponents (Pts Y₁) ≃ ConnectedComponents (Pts Y₂),
      ∀ (c : ConnectedComponents (Pts Y₁)) {C₁ C₂ : AlgebraicSpaces B S hS} (j₁ : C₁ ⟶ Y₁)
        (j₂ : C₂ ⟶ Y₂), IsOpenImmersion B S hS j₁.hom → IsOpenImmersion B S hS j₂.hom →
        Set.range (ptsMap j₁) = ConnectedComponents.mk ⁻¹' {c} →
        Set.range (ptsMap j₂) = ConnectedComponents.mk ⁻¹' {e c} →
        (∃ F : D B S hS (pullback (j₁ ≫ f₁) (j₂ ≫ f₂)), DbCoh _ F ∧
          IsEquivalenceOn (DbCoh C₁) (DbCoh C₂) (transformOver (j₁ ≫ f₁) (j₂ ≫ f₂) F)) ∧
        dimension B S hS C₁.1 C₁.2 = dimension B S hS C₂.1 C₂.2 ∧
        {d | ∃ x : Pts C₁, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d} =
          {d | ∃ x : Pts C₂, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d}) ∧
    (AlgebraicSpace.IsCohenMacaulay Y₁ ↔ AlgebraicSpace.IsCohenMacaulay Y₂) ∧
    ((AlgebraicSpace.IsCohenMacaulay Y₁ ∧ IsEquidimensional Y₁) ↔
      (AlgebraicSpace.IsCohenMacaulay Y₂ ∧ IsEquidimensional Y₂)) := by
  obtain ⟨e, he⟩ := exists_equiv_connectedComponents_of_isEquivalenceOn hf₁ hf₂ hE hΦ
  refine ⟨dimension_eq_of_isEquivalenceOn hf₁ hf₂ hE hΦ,
    ⟨e, fun c C₁ C₂ j₁ j₂ hj₁ hj₂ h₁ h₂ ↦ ?_⟩,
    isCohenMacaulay_iff_of_isEquivalenceOn hf₁ hf₂ hE hΦ,
    isCohenMacaulay_and_isEquidimensional_iff_of_isEquivalenceOn hf₁ hf₂ hE hΦ⟩
  obtain ⟨-, -, hF, hΨ, hd, hs⟩ := he c j₁ j₂ hj₁ hj₂ h₁ h₂
  exact ⟨⟨_, hF, hΨ⟩, hd, hs⟩

end FourierMukai.Invariance
