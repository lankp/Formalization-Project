/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ConnectedComponents.Correspondence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.TransformRestriction
public import TriangulatedCategories.Basic
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OpenSubspace
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Generation

/-!
# Fourier–Mukai partners and their connected components

Let $Y_1$ and $Y_2$ be proper algebraic spaces over a field that are Fourier–Mukai partners.  Then
their connected components are matched, and matched components are Fourier–Mukai partners, for the
restriction of the kernel.

## Main results

* `DCAG.Invariance.exists_equiv_connectedComponents_isEquivalenceOn`: the bijection of
  [Lan26k, Proposition 6.12], with the partnership of matched components.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Proposition 6.12.

## Tags

algebraic space, connected component, Fourier–Mukai partner
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries DCAG.Equivalence
  DCAG.IntegralTransform

universe u

namespace DCAG.Invariance

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {Y₁ Y₂ : AlgebraicSpaces B S hS}
  {f₁ : Y₁ ⟶ AlgebraicSpace.fieldSpace hS hk σ} {f₂ : Y₂ ⟶ AlgebraicSpace.fieldSpace hS hk σ}

/-- Let $j_1 \colon C \to Y_1$ and $j_2 \colon D \to Y_2$ be open immersions with closed images into
proper algebraic spaces over a field, and let $\Phi_E$ restrict to a functor $F$ from
$D^b_{\mathrm{coh}}(Y_1)$ to $D^b_{\mathrm{coh}}(Y_2)$ that restricts to an equivalence between the
essential images of $\mathbf{R}(j_1)_*$ and $\mathbf{R}(j_2)_*$.  Then the integral transform with
kernel $\mathbf{L}(j_1 \times_k j_2)^* E$ is an equivalence from $D^b_{\mathrm{coh}}(C)$ to
$D^b_{\mathrm{coh}}(D)$. -/
theorem isEquivalenceOn_transformOver_restrict (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hE : Dqc _ E)
    (hΦ : ∀ A, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A))
    {C D' : AlgebraicSpaces B S hS} {j₁ : C ⟶ Y₁} {j₂ : D' ⟶ Y₂}
    (hj₁ : IsOpenImmersion B S hS j₁.hom) (hj₂ : IsOpenImmersion B S hS j₂.hom)
    (hc₁ : IsClosed (Set.range (ptsMap j₁))) (hc₂ : IsClosed (Set.range (ptsMap j₂)))
    (h : IsEquivalenceOn (pushDbCoh j₁ hj₁ hc₁).essImage (pushDbCoh j₂ hj₂ hc₂).essImage
      ((DbCoh Y₂).lift ((DbCoh Y₁).ι ⋙ transformOver f₁ f₂ E) fun A ↦ hΦ A.obj A.property)) :
    IsEquivalenceOn (DbCoh C) (DbCoh D')
      (transformOver (j₁ ≫ f₁) (j₂ ≫ f₂) ((pull (prodMap f₁ f₂ j₁ j₂)).obj E)) := by
  obtain ⟨_, _, h₁⟩ := isProperHom_and_nonempty_restrict_transformOver_iso hf₁ hf₂ hj₁ hj₂ hc₁ hc₂
  obtain ⟨-, ⟨α⟩⟩ := h₁ E hE
  obtain ⟨_, _, _⟩ := pushDbCoh_full_faithful_isTriangulated j₁ hj₁ hc₁
  obtain ⟨_, _, _⟩ := pushDbCoh_full_faithful_isTriangulated j₂ hj₂ hc₂
  have := h.isEquivalence_comp (pullPushDbCohAdj j₂ hj₂ hc₂)
  have hle : DbCoh C ≤ Dqc C := fun _ hA ↦ hA.dqc
  exact isEquivalenceOn_of_iso (pushDbCoh j₁ hj₁ hc₁ ⋙ (DbCoh Y₂).lift
    ((DbCoh Y₁).ι ⋙ transformOver f₁ f₂ E) (fun A ↦ hΦ A.obj A.property) ⋙
      pullDbCohOfIsOpenImmersion j₂ hj₂)
      (Functor.isoWhiskerLeft (ObjectProperty.ιOfLE hle) α)

/-- The first part of **Proposition 6.12** (`prop:connected_components`): the connected components
of Fourier–Mukai partners $Y_1$ and $Y_2$ that are proper over a field are matched, and matched
components are Fourier–Mukai partners.  A component is given by any open immersion with that
image. -/
theorem exists_equiv_connectedComponents_isEquivalenceOn (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (h : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E)) :
    ∃ e : ConnectedComponents (Pts Y₁) ≃ ConnectedComponents (Pts Y₂),
      ∀ (c : ConnectedComponents (Pts Y₁)) {C D' : AlgebraicSpaces B S hS} (j₁ : C ⟶ Y₁)
        (j₂ : D' ⟶ Y₂), IsOpenImmersion B S hS j₁.hom → IsOpenImmersion B S hS j₂.hom →
        Set.range (ptsMap j₁) = ConnectedComponents.mk ⁻¹' {c} →
        Set.range (ptsMap j₂) = ConnectedComponents.mk ⁻¹' {e c} →
          IsProperHom (j₁ ≫ f₁) ∧ IsProperHom (j₂ ≫ f₂) ∧
          DbCoh _ ((pull (prodMap f₁ f₂ j₁ j₂)).obj E) ∧
          IsEquivalenceOn (DbCoh C) (DbCoh D')
            (transformOver (j₁ ≫ f₁) (j₂ ≫ f₂) ((pull (prodMap f₁ f₂ j₁ j₂)).obj E)) := by
  obtain ⟨hΦ, _⟩ :=
    CategoricalPreliminaries.isEquivalenceOn_iff_exists.1 h
  have hY₁ := isNoetherianSpace_of_isProperHom_fieldSpace hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom_fieldSpace hf₂
  let F := (DbCoh Y₂).lift ((DbCoh Y₁).ι ⋙ transformOver f₁ f₂ E) fun A ↦ hΦ A.obj A.property
  have : F.IsTriangulated := ObjectProperty.isTriangulated_lift _ _ _
  obtain ⟨e, he, -⟩ := existsUnique_equiv_connectedComponents hY₁ hY₂ F
  refine ⟨e, fun c C D' j₁ j₂ hj₁ hj₂ hr₁ hr₂ ↦ ?_⟩
  have hc₁ : IsClosed (Set.range (ptsMap j₁)) := hr₁ ▸ (isClopen_componentSet hY₁ c).1
  have hc₂ : IsClosed (Set.range (ptsMap j₂)) := hr₂ ▸ (isClopen_componentSet hY₂ (e c)).1
  refine ⟨isProperHom_comp_of_isOpenImmersion hf₁ hj₁ hc₁,
    isProperHom_comp_of_isOpenImmersion hf₂ hj₂ hc₂,
    dbCoh_pull (isFlatHom_prodMap f₁ f₂ (isFlatHom_of_isOpenImmersion j₁ hj₁)
      (isFlatHom_of_isOpenImmersion j₂ hj₂)) hE,
    isEquivalenceOn_transformOver_restrict hf₁ hf₂ hE.dqc hΦ hj₁ hj₂ hc₁ hc₂ ?_⟩
  rw [essImage_pushDbCoh_eq hj₁ hc₁ (Openness.isOpenImmersion_openPointsSubspaceHom _ _)
      (isClosed_range_componentι hY₁ c)
        (hr₁.trans (Openness.range_ptsMap_openPointsSubspaceHom _ _).symm),
    essImage_pushDbCoh_eq hj₂ hc₂ (Openness.isOpenImmersion_openPointsSubspaceHom _ _)
      (isClosed_range_componentι hY₂ (e c))
        (hr₂.trans (Openness.range_ptsMap_openPointsSubspaceHom _ _).symm)]
  exact he c

end DCAG.Invariance
