/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.CohenMacaulay.ClosedPointDepth
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.CohenMacaulay.EtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.OpenImmersion
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ConnectedComponents.Decomposition
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.ComponentInvariants

/-!
# The Cohen–Macaulay property is a Fourier–Mukai invariant

Let $Y_1$ and $Y_2$ be proper algebraic spaces over a field that are Fourier–Mukai partners.  Then
$Y_1$ is Cohen–Macaulay, respectively Cohen–Macaulay and equidimensional, if and only if $Y_2$ is.

## Main results

* `DCAG.Invariance.isCohenMacaulay_iff_forall_connectedComponent`: a proper algebraic space
  is Cohen–Macaulay if and only if its connected components are.
* `DCAG.Invariance.isCohenMacaulay_iff_of_isEquivalenceOn` and
  `DCAG.Invariance.isCohenMacaulay_and_isEquidimensional_iff_of_isEquivalenceOn`:
  [Lan26k, Proposition 6.15].

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Proposition 6.15.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.IntegralTransform

universe u

namespace DCAG.Invariance

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}

/-- A proper algebraic space over a field is Cohen–Macaulay if and only if each of its connected
components, as an open subspace, is Cohen–Macaulay. -/
theorem isCohenMacaulay_iff_forall_connectedComponent {Y : AlgebraicSpaces B S hS}
    {f : Y ⟶ AlgebraicSpace.fieldSpace hS hk σ} (hf : IsProperHom f) :
    AlgebraicSpace.IsCohenMacaulay Y ↔ ∀ (c : ConnectedComponents (Pts Y))
      {C : AlgebraicSpaces B S hS}
      (j : C ⟶ Y), IsOpenImmersion B S hS j.hom →
        Set.range (ptsMap j) = ConnectedComponents.mk ⁻¹'
          {c} → AlgebraicSpace.IsCohenMacaulay C := by
  have hY := isNoetherianSpace_of_isProperHom_fieldSpace hf
  have hN := hY.2.2
  refine ⟨fun h c C j hj _ ↦ h.of_isEtale hN (isEtale_of_isOpenImmersion B S hS hj),
    fun h ↦ AlgebraicSpace.isCohenMacaulay_iff.2 fun y ↦ ?_⟩
  have hj := Openness.isOpenImmersion_openPointsSubspaceHom _ (isClopen_componentSet hY y).2
  have hc := Openness.range_ptsMap_openPointsSubspaceHom _ (isClopen_componentSet hY y).2
  obtain ⟨x, hx⟩ : y ∈ Set.range (ptsMap (AlgebraicSpace.componentι hY y)) := hc ▸ rfl
  exact hx ▸ (isCohenMacaulayAt_ptsMap_iff_of_isEtale hN (isEtale_of_isOpenImmersion B S hS hj) x).2
    (AlgebraicSpace.isCohenMacaulay_iff.1 (h _ _ hj hc) x)

variable {Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ AlgebraicSpace.fieldSpace hS hk σ}
  {f₂ : Y₂ ⟶ AlgebraicSpace.fieldSpace hS hk σ}

/-- **Proposition 6.15** (`prop:cm_invariance`), second claim: being Cohen–Macaulay and
equidimensional is a Fourier–Mukai invariant.

Source statement: "Let $f_i\colon Y_i\to\operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field. Assume that $Y_1$ and $Y_2$ are Fourier–Mukai partners given by some
$E\in D^b_{\operatorname{coh}}(Y_1\times_k Y_2)$. [...] Moreover, $Y_1$ is Cohen–Macaulay and
equidimensional if, and only if, $Y_2$ is such." -/
@[paper Lan26k "prop:cm_invariance" "(equidimensional)"]
theorem isCohenMacaulay_and_isEquidimensional_iff_of_isEquivalenceOn (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (hΦ : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E)) :
    (AlgebraicSpace.IsCohenMacaulay Y₁ ∧ IsEquidimensional Y₁) ↔
      (AlgebraicSpace.IsCohenMacaulay Y₂ ∧ IsEquidimensional Y₂) := by
  have hn := nonempty_pts_iff_of_isEquivalenceOn hΦ
  cases isEmpty_or_nonempty (Pts Y₁) with
  | inl h₁ =>
    have h₂ : IsEmpty (Pts Y₂) := not_nonempty_iff.1 fun h ↦ not_nonempty_iff.2 h₁ (hn.2 h)
    exact iff_of_true
      ⟨AlgebraicSpace.isCohenMacaulay_iff.2 isEmptyElim, isEquidimensional_iff.2 isEmptyElim⟩
      ⟨AlgebraicSpace.isCohenMacaulay_iff.2 isEmptyElim, isEquidimensional_iff.2 isEmptyElim⟩
  | inr h₁ =>
    have h₂ := hn.1 h₁
    obtain ⟨hd₁, -, hl₁⟩ := isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType hf₁
    obtain ⟨hd₂, -, hl₂⟩ := isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType hf₂
    have h := Set.ext_iff.1 (setOf_localRingDepth_eq_of_isEquivalenceOn hf₁ hf₂ hE hΦ)
    rw [isCohenMacaulay_and_isEquidimensional_iff hd₁ hl₁,
      isCohenMacaulay_and_isEquidimensional_iff hd₂ hl₂,
      dimension_eq_of_isEquivalenceOn hf₁ hf₂ hE hΦ]
    refine ⟨fun H y hy ↦ ?_, fun H x hx ↦ ?_⟩
    · obtain ⟨x, hx, hxy⟩ := (h _).2 ⟨y, hy, rfl⟩
      exact hxy ▸ H x hx
    · obtain ⟨y, hy, hxy⟩ := (h _).1 ⟨x, hx, rfl⟩
      exact hxy ▸ H y hy

/-- **Proposition 6.15** (`prop:cm_invariance`), first claim: being Cohen–Macaulay is a
Fourier–Mukai invariant.

Source statement: "Let $f_i\colon Y_i\to\operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field. Assume that $Y_1$ and $Y_2$ are Fourier–Mukai partners given by some
$E\in D^b_{\operatorname{coh}}(Y_1\times_k Y_2)$. Then $Y_1$ is Cohen–Macaulay if, and only if,
$Y_2$ is Cohen–Macaulay." -/
@[paper Lan26k "prop:cm_invariance" "(Cohen–Macaulay)"]
theorem isCohenMacaulay_iff_of_isEquivalenceOn (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (hΦ : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E)) :
    AlgebraicSpace.IsCohenMacaulay Y₁ ↔ AlgebraicSpace.IsCohenMacaulay Y₂ := by
  obtain ⟨e, he⟩ := exists_equiv_connectedComponents_of_isEquivalenceOn hf₁ hf₂ hE hΦ
  have hY₁ := isNoetherianSpace_of_isProperHom_fieldSpace hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom_fieldSpace hf₂
  have key (c) {C D' : AlgebraicSpaces B S hS} (j₁ : C ⟶ Y₁) (j₂ : D' ⟶ Y₂)
      (hj₁ : IsOpenImmersion B S hS j₁.hom) (hj₂ : IsOpenImmersion B S hS j₂.hom)
      (h₁ : Set.range (ptsMap j₁) = ConnectedComponents.mk ⁻¹' {c})
      (h₂ : Set.range (ptsMap j₂) = ConnectedComponents.mk ⁻¹' {e c}) :
      AlgebraicSpace.IsCohenMacaulay C ↔ AlgebraicSpace.IsCohenMacaulay D' := by
    obtain ⟨hp₁, hp₂, hF, hΨ, -⟩ := he c j₁ j₂ hj₁ hj₂ h₁ h₂
    have := connectedSpace_pts_of_range_ptsMap_eq hj₁ h₁
    have := connectedSpace_pts_of_range_ptsMap_eq hj₂ h₂
    obtain ⟨hd₁, -, hl₁⟩ := isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType hp₁
    obtain ⟨hd₂, -, hl₂⟩ := isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType hp₂
    have h := isCohenMacaulay_and_isEquidimensional_iff_of_isEquivalenceOn hp₁ hp₂ hF hΨ
    exact ⟨fun H ↦ (h.1 ⟨H, isEquidimensional_of_isCohenMacaulay hd₁ hl₁ H⟩).1,
      fun H ↦ (h.2 ⟨H, isEquidimensional_of_isCohenMacaulay hd₂ hl₂ H⟩).1⟩
  rw [isCohenMacaulay_iff_forall_connectedComponent hf₁,
    isCohenMacaulay_iff_forall_connectedComponent hf₂]
  refine ⟨fun H c D' j₂ hj₂ h₂ ↦ ?_, fun H c C j₁ hj₁ h₁ ↦ ?_⟩
  · have ho := (isClopen_componentSet hY₁ (e.symm c)).2
    have hj₁ := Openness.isOpenImmersion_openPointsSubspaceHom _ ho
    have h₁ := Openness.range_ptsMap_openPointsSubspaceHom _ ho
    exact (key _ _ j₂ hj₁ hj₂ h₁ (by rw [h₂, e.apply_symm_apply])).1 (H _ _ hj₁ h₁)
  · have ho := (isClopen_componentSet hY₂ (e c)).2
    have hj₂ := Openness.isOpenImmersion_openPointsSubspaceHom _ ho
    have h₂ := Openness.range_ptsMap_openPointsSubspaceHom _ ho
    exact (key _ j₁ _ hj₁ hj₂ h₁ h₂).2 (H _ _ hj₂ h₂)

end DCAG.Invariance
