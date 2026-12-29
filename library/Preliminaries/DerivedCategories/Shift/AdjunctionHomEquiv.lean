/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Transposes of morphisms to shifted objects

For an adjunction which commutes with the shifts, transposition is compatible with morphisms
`X₁ ⟶ X₂⟦a⟧`.

## Main results

* `CategoryTheory.Adjunction.homEquiv_comp_map_comp_commShiftIso`: the compatibility.

## Tags

adjunction, shift
-/

public section

open CategoryTheory

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
  {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A] [F.CommShift A] [G.CommShift A]
  [adj.CommShift A]

/-- Let `F ⊣ G` be an adjunction which commutes with the shifts.  If `b₁ : F(X₁) ⟶ Y₁` and
`b₂ : F(X₂) ⟶ Y₂` intertwine `F(u)` with `v`, for `u : X₁ ⟶ X₂⟦a⟧` and `v : Y₁ ⟶ Y₂⟦a⟧`, then their
transposes intertwine `u` with `G(v)`. -/
theorem homEquiv_comp_map_comp_commShiftIso (a : A) {X₁ X₂ : C} {Y₁ Y₂ : D} (u : X₁ ⟶ X₂⟦a⟧)
    (v : Y₁ ⟶ Y₂⟦a⟧) (b₁ : F.obj X₁ ⟶ Y₁) (b₂ : F.obj X₂ ⟶ Y₂)
    (h : b₁ ≫ v = F.map u ≫ (F.commShiftIso a).hom.app X₂ ≫ b₂⟦a⟧') :
    adj.homEquiv _ _ b₁ ≫ G.map v ≫ (G.commShiftIso a).hom.app Y₂ =
      u ≫ (adj.homEquiv _ _ b₂)⟦a⟧' := by
  have h₁ := adj.unit_app_commShiftIso_hom_app A a X₂
  have h₂ := (G.commShiftIso a).hom.naturality b₂
  have h₄ : adj.homEquiv _ _ b₁ ≫ G.map v = adj.homEquiv _ _ (b₁ ≫ v) :=
    (adj.homEquiv_naturality_right b₁ v).symm
  rw [reassoc_of% h₄, h, homEquiv_naturality_left, homEquiv_unit, homEquiv_unit]
  simp only [Functor.commShiftIso_comp_hom_app, Functor.comp_map, Functor.map_comp,
    Category.assoc] at h₁ h₂ ⊢
  rw [h₂, reassoc_of% h₁]

end CategoryTheory.Adjunction
