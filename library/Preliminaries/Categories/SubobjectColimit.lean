/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Subobjects of the target of an epimorphism out of a colimit

Let `c` be a colimit cocone and `f : c.pt ⟶ F` an epimorphism.  A subobject of `F` which
contains the images of all the composites `c.ι.app j ≫ f` is `F` itself.

## Main results

* `CategoryTheory.Subobject.eq_top_of_forall_imageSubobject_comp_le`: the statement above.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [HasImages C] [Balanced C] {J : Type*} [Category* J]
  {D : J ⥤ C} {c : Cocone D}

/-- A subobject of the target of an epimorphism `f : c.pt ⟶ F` out of the point of a colimit
cocone `c` which contains the image of `c.ι.app j ≫ f` for every `j` is the whole of `F`. -/
theorem eq_top_of_forall_imageSubobject_comp_le (hc : IsColimit c) {F : C} (f : c.pt ⟶ F)
    [Epi f] (M : Subobject F) (hM : ∀ j, imageSubobject (c.ι.app j ≫ f) ≤ M) : M = ⊤ := by
  let t (j : J) : D.obj j ⟶ (M : C) :=
    factorThruImageSubobject (c.ι.app j ≫ f) ≫ ofLE _ M (hM j)
  have ht (j : J) : t j ≫ M.arrow = c.ι.app j ≫ f := by
    simp only [t, Category.assoc, ofLE_arrow, imageSubobject_arrow_comp]
  let d : Cocone D := Cocone.mk (M : C)
    { app := t
      naturality := fun i j p ↦ (cancel_mono M.arrow).1 (by simp [ht]) }
  have hgf : hc.desc d ≫ M.arrow = f := hc.hom_ext fun j ↦ by
    rw [← Category.assoc, hc.fac d j]
    exact ht j
  have : Epi (hc.desc d ≫ M.arrow) := hgf ▸ ‹Epi f›
  have : Epi M.arrow := epi_of_epi (hc.desc d) M.arrow
  simpa using (epi_iff_mk_eq_top M.arrow).mp this

end CategoryTheory.Subobject
