/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Field.Equiv
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Functors which are fully faithful on a full subcategory

## Main results

* `CategoryTheory.ObjectProperty.isField_end_obj`: they preserve the objects whose endomorphism ring
  is a field.
* `CategoryTheory.ObjectProperty.hom_shift_eq_zero`: they preserve the vanishing of the morphisms
  from an object to a shift of it.

## Tags

full subcategory, fully faithful functor
-/

public section

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) (P : ObjectProperty C)
  [(P.ι ⋙ F).Full] [(P.ι ⋙ F).Faithful]

/-- A functor which is fully faithful on the full subcategory given by `P` maps an object with
`P` whose endomorphism ring is a field to such an object. -/
theorem ObjectProperty.isField_end_obj [Preadditive C] [Preadditive D] {X : C} (hX : P X)
    (h : IsField (End X)) : IsField (End (F.obj X)) := by
  let e : End X ≃* End (F.obj X) := (P.fullyFaithfulι.mulEquivEnd ⟨X, hX⟩).symm.trans
    ((Functor.FullyFaithful.ofFullyFaithful (P.ι ⋙ F)).mulEquivEnd ⟨X, hX⟩)
  exact e.symm.isField h

omit [(P.ι ⋙ F).Faithful] in
/-- A functor which commutes with shifts and is full on the full subcategory given by `P`
preserves the vanishing of the morphisms $X \to X[i]$. -/
theorem ObjectProperty.hom_shift_eq_zero [Preadditive C] [Preadditive D] [HasShift C ℤ]
    [HasShift D ℤ] [F.CommShift ℤ] [F.PreservesZeroMorphisms] {X : C} (hX : P X) {i : ℤ}
    (hXi : P (X⟦i⟧)) (h : ∀ g : X ⟶ X⟦i⟧, g = 0) (g : F.obj X ⟶ (F.obj X)⟦i⟧) : g = 0 := by
  obtain ⟨t, ht⟩ := (P.ι ⋙ F).map_surjective (X := ⟨X, hX⟩) (Y := ⟨X⟦i⟧, hXi⟩)
    (g ≫ (F.commShiftIso i).inv.app X)
  have h1 : F.map t.hom = g ≫ (F.commShiftIso i).inv.app X := ht
  rw [h t.hom, F.map_zero] at h1
  exact (Preadditive.IsIso.comp_right_eq_zero g ((F.commShiftIso i).inv.app X)).1 h1.symm

end CategoryTheory
