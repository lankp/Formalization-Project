/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Extending a morphism by zero to a natural family

Let `F` and `G` be functors, `Z` an object and `e : F Z ⟶ G Z` a morphism commuting with the
endomorphisms of `Z`. On a class `I` of objects consider the family `F X ⟶ G X` that is `e` for `X`
isomorphic to `Z` and zero otherwise. It is natural on `I` if `e` is annihilated by the morphisms
from and to the objects of `I` that are not isomorphic to `Z`.

## Main definitions

* `CategoryTheory.extendByZero`: the family.

## Main results

* `CategoryTheory.extendByZero_naturality`: it is natural on `I`.
-/

@[expose] public noncomputable section

namespace CategoryTheory

open Limits

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]
  {F G : C ⥤ D} {Z : C}

open Classical in
/-- The morphism `F X ⟶ G X` that is `e` if `X` is isomorphic to `Z`, and zero otherwise. -/
def extendByZero (e : F.obj Z ⟶ G.obj Z) (X : C) : F.obj X ⟶ G.obj X :=
  if h : Nonempty (X ≅ Z) then F.map h.some.hom ≫ e ≫ G.map h.some.inv else 0

variable {e : F.obj Z ⟶ G.obj Z}

/-- The extension by zero of `e : F Z ⟶ G Z` is zero at every object `X` that is not isomorphic to
`Z`. -/
theorem extendByZero_of_isEmpty {X : C} (h : IsEmpty (X ≅ Z)) : extendByZero e X = 0 :=
  dite_eq_right (not_nonempty_iff.2 h)

variable (hend : ∀ f : Z ⟶ Z, F.map f ≫ e = e ≫ G.map f)

include hend in
/-- If `e : F Z ⟶ G Z` commutes with the endomorphisms of `Z`, its extension by zero at an object
`X` is `F i ≫ e ≫ G i⁻¹` for every isomorphism `i : X ≅ Z`. -/
theorem extendByZero_eq {X : C} (i : X ≅ Z) :
    extendByZero e X = F.map i.hom ≫ e ≫ G.map i.inv := by
  have h : Nonempty (X ≅ Z) := ⟨i⟩
  rw [extendByZero, dite_eq_left h, ← cancel_epi (F.map i.inv),
    ← cancel_mono (G.map h.some.hom)]
  have h' := hend (i.inv ≫ h.some.hom)
  simp only [Category.assoc, Functor.map_comp] at h'
  simp [h']

include hend in
/-- If `e : F Z ⟶ G Z` commutes with the endomorphisms of `Z`, its extension by zero at `Z` is
`e`. -/
@[simp]
theorem extendByZero_self : extendByZero e Z = e := by
  simp [extendByZero_eq hend (Iso.refl Z)]

include hend in
/-- **The extension by zero is natural** on a class `I` of objects, if the morphisms from and to the
objects of `I` not isomorphic to `Z` annihilate `e`. -/
theorem extendByZero_naturality {I : ObjectProperty C}
    (hto : ∀ X, I X → IsEmpty (X ≅ Z) → ∀ f : X ⟶ Z, F.map f ≫ e = 0)
    (hfrom : ∀ X, I X → IsEmpty (X ≅ Z) → ∀ f : Z ⟶ X, e ≫ G.map f = 0)
    ⦃X Y : C⦄ (hX : I X) (hY : I Y) (f : X ⟶ Y) :
    F.map f ≫ extendByZero e Y = extendByZero e X ≫ G.map f := by
  rcases isEmpty_or_nonempty (X ≅ Z) with hXZ | ⟨⟨i⟩⟩ <;>
    rcases isEmpty_or_nonempty (Y ≅ Z) with hYZ | ⟨⟨j⟩⟩
  · rw [extendByZero_of_isEmpty hXZ, extendByZero_of_isEmpty hYZ, comp_zero, zero_comp]
  · rw [extendByZero_of_isEmpty hXZ, zero_comp, extendByZero_eq hend j, ← F.map_comp_assoc,
      reassoc_of% hto X hX hXZ (f ≫ j.hom), zero_comp]
  · rw [extendByZero_of_isEmpty hYZ, comp_zero, extendByZero_eq hend i, Category.assoc,
      Category.assoc, ← G.map_comp, hfrom Y hY hYZ, comp_zero]
  · have h := hend (i.inv ≫ f ≫ j.hom)
    rw [extendByZero_eq hend i, extendByZero_eq hend j, ← cancel_epi (F.map i.inv),
      ← cancel_mono (G.map j.hom)]
    simp only [Category.assoc, Functor.map_comp] at h
    simp [h]

end CategoryTheory
