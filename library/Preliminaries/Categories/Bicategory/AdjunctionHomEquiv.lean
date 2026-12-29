/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The Hom-bijections of an adjunction in a bicategory

An adjunction `l ⊣ r` in a bicategory gives bijections `(g ⟶ l ≫ h) ≃ (r ≫ g ⟶ h)`
(`CategoryTheory.Bicategory.Adjunction.homEquiv₁`) and `(g ≫ l ⟶ h) ≃ (g ⟶ h ≫ r)`
(`CategoryTheory.Bicategory.Adjunction.homEquiv₂`).

## Main results

* `CategoryTheory.Bicategory.Adjunction.homEquiv₁_comp`,
  `CategoryTheory.Bicategory.Adjunction.homEquiv₁_comp_whiskerLeft`,
  `CategoryTheory.Bicategory.Adjunction.homEquiv₂_comp`,
  `CategoryTheory.Bicategory.Adjunction.homEquiv₂_whiskerRight_comp`: the bijections are natural.
* `CategoryTheory.Bicategory.Adjunction.comp_homEquiv₁`,
  `CategoryTheory.Bicategory.Adjunction.comp_homEquiv₂`: the bijections of a composite adjunction
  are the composites of the bijections of its factors.
-/

public section

namespace CategoryTheory.Bicategory.Adjunction

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c d x : B}

/-- The bijection `homEquiv₁` is natural in the source. -/
theorem homEquiv₁_comp {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {g g' : b ⟶ d}
    {h : c ⟶ d} (m : g' ⟶ g) (γ : g ⟶ l ≫ h) :
    adj.homEquiv₁ (m ≫ γ) = r ◁ m ≫ adj.homEquiv₁ γ := by
  simp [homEquiv₁_apply]

/-- The bijection `homEquiv₁` is natural in the target. -/
theorem homEquiv₁_comp_whiskerLeft {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {g : b ⟶ d}
    {h h' : c ⟶ d} (γ : g ⟶ l ≫ h) (k : h ⟶ h') :
    adj.homEquiv₁ (γ ≫ l ◁ k) = adj.homEquiv₁ γ ≫ k := by
  simp only [homEquiv₁_apply, whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

/-- The bijection `homEquiv₂` is natural in the target. -/
theorem homEquiv₂_comp {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {g : a ⟶ b}
    {h h' : a ⟶ c} (α : g ≫ l ⟶ h) (k : h ⟶ h') :
    adj.homEquiv₂ (α ≫ k) = adj.homEquiv₂ α ≫ k ▷ r := by
  simp [homEquiv₂_apply]

/-- The bijection `homEquiv₂` is natural in the source. -/
theorem homEquiv₂_whiskerRight_comp {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {g g' : a ⟶ b}
    {h : a ⟶ c} (m : g' ⟶ g) (α : g ≫ l ⟶ h) :
    adj.homEquiv₂ (m ▷ l ≫ α) = m ≫ adj.homEquiv₂ α := by
  simp only [homEquiv₂_apply, comp_whiskerRight]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  simp

/-- The bijection `homEquiv₁` of a composite adjunction is the composite of those of its factors. -/
theorem comp_homEquiv₁ {l : b ⟶ c} {r : c ⟶ b} {l' : c ⟶ d} {r' : d ⟶ c} (adj : l ⊣ r)
    (adj' : l' ⊣ r') {g : b ⟶ x} {h : d ⟶ x} (γ : g ⟶ (l ≫ l') ≫ h) :
    (adj.comp adj').homEquiv₁ γ =
      (α_ r' r g).hom ≫ adj'.homEquiv₁ (adj.homEquiv₁ (γ ≫ (α_ l l' h).hom)) := by
  simp only [homEquiv₁_apply]
  dsimp [comp]
  bicategory

/-- The bijection `homEquiv₂` of a composite adjunction is the composite of those of its factors. -/
theorem comp_homEquiv₂ {l : b ⟶ c} {r : c ⟶ b} {l' : c ⟶ d} {r' : d ⟶ c} (adj : l ⊣ r)
    (adj' : l' ⊣ r') {g : a ⟶ b} {h : a ⟶ d} (α : g ≫ l ≫ l' ⟶ h) :
    (adj.comp adj').homEquiv₂ α =
      adj.homEquiv₂ (adj'.homEquiv₂ ((α_ g l l').hom ≫ α)) ≫ (α_ h r' r).hom := by
  simp only [homEquiv₂_apply]
  dsimp [comp]
  bicategory

end CategoryTheory.Bicategory.Adjunction
