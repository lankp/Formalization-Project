/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Preliminaries.Categories.Monoidal.InvertibleObjectDual

/-!
# Pairs of inverse objects of a symmetric monoidal category

## Main definitions

* `CategoryTheory.MonoidalCategory.tensorCancelIso`,
  `CategoryTheory.MonoidalCategory.tensorCancelIso₂`,
  `CategoryTheory.MonoidalCategory.tensorCancelIso₃`: cancelling inverse pairs in a product.

## Main results

* `CategoryTheory.MonoidalCategory.nonempty_iso_of_tensor_iso`: an inverse is unique up to
  isomorphism.
* `CategoryTheory.MonoidalCategory.exists_exactPairing_isIso`: a pair of inverse objects is an exact
  pairing with invertible structure morphisms.
-/

@[expose] public noncomputable section

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

/-- Two objects inverse to the same object are isomorphic. -/
theorem nonempty_iso_of_tensor_iso {A B B' : C} (e : A ⊗ B ≅ 𝟙_ C) (e' : A ⊗ B' ≅ 𝟙_ C) :
    Nonempty (B ≅ B') :=
  ⟨(ρ_ B).symm ≪≫ whiskerLeftIso B e'.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (β_ B A ≪≫ e) B' ≪≫ λ_ B'⟩

/-- The products of two pairs of inverse objects are inverse. -/
def tensorInverseIso {A A' B B' : C} (h : A ⊗ A' ≅ 𝟙_ C) (h' : B ⊗ B' ≅ 𝟙_ C) :
    (A ⊗ B) ⊗ A' ⊗ B' ≅ 𝟙_ C :=
  (⟨tensorμ A B A' B', tensorδ A B A' B', by simp, by simp⟩ :
    (A ⊗ B) ⊗ A' ⊗ B' ≅ (A ⊗ A') ⊗ B ⊗ B') ≪≫ (h ⊗ᵢ h') ≪≫ λ_ _

/-- An inverse pair of factors is cancelled. -/
def tensorCancelIso {A B T : C} (h : A ⊗ B ≅ 𝟙_ C) : (T ⊗ A) ⊗ B ≅ T :=
  α_ _ _ _ ≪≫ whiskerLeftIso T h ≪≫ ρ_ T

/-- A pair of inverse objects is an exact pairing whose two structure morphisms are invertible. -/
theorem exists_exactPairing_isIso {A B : C} (h : A ⊗ B ≅ 𝟙_ C) :
    ∃ P : ExactPairing A B, IsIso P.coevaluation' ∧ IsIso P.evaluation' := by
  let h' : HasInverse A := ⟨B, h, β_ _ _ ≪≫ h⟩
  let P : ExactPairing A B := h'.exactPairing
  have hc : (η_ A B : 𝟙_ C ⟶ A ⊗ B) = h.inv := h'.coevaluation_exactPairing
  have h₁ : IsIso (η_ A B) := by
    rw [hc]
    infer_instance
  have : (tensorLeft A).IsEquivalence := h'.tensorLeftEquivalence.isEquivalence_functor
  have h₂ : IsIso (A ◁ ε_ A B) := by
    have e := ExactPairing.evaluation_coevaluation A B
    have : IsIso (η_ A B ▷ A ≫ (α_ _ _ _).hom ≫ A ◁ ε_ A B) := by
      rw [e]
      infer_instance
    have := IsIso.of_isIso_comp_left (η_ A B ▷ A) ((α_ _ _ _).hom ≫ A ◁ ε_ A B)
    exact IsIso.of_isIso_comp_left (α_ A B A).hom _
  have : IsIso ((tensorLeft A).map (ε_ A B)) := h₂
  have h₃ : IsIso (ε_ A B) := isIso_of_reflects_iso (ε_ A B) (tensorLeft A)
  exact ⟨P, h₁, h₃⟩

/-- The product of two inverse pairs is an inverse pair. -/
def tensorCancelIso₂ {g g' k k' : C} (a : g' ⊗ g ≅ 𝟙_ C) (b : k' ⊗ k ≅ 𝟙_ C) :
    (g' ⊗ k') ⊗ (g ⊗ k) ≅ 𝟙_ C :=
  ⟨tensorμ _ _ _ _, tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩ ≪≫
    (a ⊗ᵢ b) ≪≫ λ_ _

/-- Two inverse pairs of factors are cancelled in a product with a further factor. -/
def tensorCancelIso₃ {g g' k k' l : C} (a : g' ⊗ g ≅ 𝟙_ C) (b : k' ⊗ k ≅ 𝟙_ C) :
    (g' ⊗ k') ⊗ (g ⊗ (k ⊗ l)) ≅ l :=
  ⟨tensorμ _ _ _ _, tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩ ≪≫
    (a ⊗ᵢ ((α_ _ _ _).symm ≪≫ whiskerRightIso b l ≪≫ λ_ l)) ≪≫ λ_ l

end CategoryTheory.MonoidalCategory
