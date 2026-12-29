/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Idempotent complete full subcategories

## Main results

* `CategoryTheory.ObjectProperty.isStableUnderRetracts_of_isIdempotentComplete`: a full subcategory
  that is idempotent complete is closed under direct summands.

## Tags

idempotent complete, retract, object property
-/

public section

namespace CategoryTheory.ObjectProperty

/-- A property whose full subcategory is idempotent complete is closed under direct summands. -/
theorem isStableUnderRetracts_of_isIdempotentComplete {C : Type*} [Category* C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [IsIdempotentComplete P.FullSubcategory] :
    P.IsStableUnderRetracts where
  of_retract {Y X} h hX := by
    obtain ⟨Z, i, e, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split
      (⟨X, hX⟩ : P.FullSubcategory) (homMk (h.r ≫ h.i)) (hom_ext _ (by simp))
    have h₁' : i.hom ≫ e.hom = 𝟙 Z.obj := congrArg (·.hom) h₁
    have h₂' : e.hom ≫ i.hom = h.r ≫ h.i := congrArg (·.hom) h₂
    exact P.prop_of_iso
      { hom := i.hom ≫ h.r
        inv := h.i ≫ e.hom
        hom_inv_id := by
          rw [Category.assoc, ← Category.assoc h.r, ← h₂', Category.assoc, h₁', Category.comp_id,
            h₁']
        inv_hom_id := by
          rw [Category.assoc, ← Category.assoc e.hom, h₂', Category.assoc, h.retract,
            Category.comp_id, h.retract] } Z.property

end CategoryTheory.ObjectProperty
