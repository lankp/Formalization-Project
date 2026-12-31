/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.NatIso

/-!
# Isomorphisms of functors of two and three variables

An isomorphism of functors of several variables is given by isomorphisms of their values which are
natural in each variable.

## Main definitions

* `CategoryTheory.NatIso.ofComponents₂`, `CategoryTheory.NatIso.ofComponents₃`: the isomorphisms of
  functors of two and of three variables with given components.
-/

@[expose] public section

namespace CategoryTheory.NatIso

variable {C₁ C₂ C₃ D : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [Category* D]

/-- The isomorphism of functors of two variables with given components, natural in each variable. -/
@[simps!]
def ofComponents₂ {F G : C₁ ⥤ C₂ ⥤ D} (e : ∀ X₁ X₂, (F.obj X₁).obj X₂ ≅ (G.obj X₁).obj X₂)
    (h₁ : ∀ {X₁ Y₁ : C₁} (u : X₁ ⟶ Y₁) (X₂ : C₂),
      (F.map u).app X₂ ≫ (e Y₁ X₂).hom = (e X₁ X₂).hom ≫ (G.map u).app X₂)
    (h₂ : ∀ (X₁ : C₁) {X₂ Y₂ : C₂} (u : X₂ ⟶ Y₂),
      (F.obj X₁).map u ≫ (e X₁ Y₂).hom = (e X₁ X₂).hom ≫ (G.obj X₁).map u) : F ≅ G :=
  NatIso.ofComponents (fun X₁ ↦ NatIso.ofComponents (e X₁) (h₂ X₁)) fun u ↦ by
    ext X₂
    exact h₁ u X₂

/-- The isomorphism of functors of three variables with given components, natural in each
variable. -/
@[simps!]
def ofComponents₃ {F G : C₁ ⥤ C₂ ⥤ C₃ ⥤ D}
    (e : ∀ X₁ X₂ X₃, ((F.obj X₁).obj X₂).obj X₃ ≅ ((G.obj X₁).obj X₂).obj X₃)
    (h₁ : ∀ {X₁ Y₁ : C₁} (u : X₁ ⟶ Y₁) (X₂ : C₂) (X₃ : C₃),
      ((F.map u).app X₂).app X₃ ≫ (e Y₁ X₂ X₃).hom =
        (e X₁ X₂ X₃).hom ≫ ((G.map u).app X₂).app X₃)
    (h₂ : ∀ (X₁ : C₁) {X₂ Y₂ : C₂} (u : X₂ ⟶ Y₂) (X₃ : C₃),
      ((F.obj X₁).map u).app X₃ ≫ (e X₁ Y₂ X₃).hom =
        (e X₁ X₂ X₃).hom ≫ ((G.obj X₁).map u).app X₃)
    (h₃ : ∀ (X₁ : C₁) (X₂ : C₂) {X₃ Y₃ : C₃} (u : X₃ ⟶ Y₃),
      ((F.obj X₁).obj X₂).map u ≫ (e X₁ X₂ Y₃).hom =
        (e X₁ X₂ X₃).hom ≫ ((G.obj X₁).obj X₂).map u) : F ≅ G :=
  NatIso.ofComponents (fun X₁ ↦ ofComponents₂ (e X₁) (h₂ X₁) (h₃ X₁)) fun u ↦ by
    ext X₂ X₃
    exact h₁ u X₂ X₃

end CategoryTheory.NatIso
