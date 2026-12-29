/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Functors that commute with shifts and morphisms `K⟦-1⟧ ⟶ K`

A morphism `w : K⟦-1⟧ ⟶ K` is the same as the morphism `K ≅ K⟦-1⟧⟦1⟧ ⟶ K⟦1⟧` given by its shift. A
functor that commutes with the shifts respects this correspondence.

## Main results

* `CategoryTheory.Functor.map_shiftFunctorCompIsoId_inv_comp_shift`: the compatibility.
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] (H : C ⥤ D)
  [H.CommShift ℤ]

/-- Let `w : K⟦-1⟧ ⟶ K` and `φ : E⟦-1⟧ ⟶ E` correspond to each other under `t : H K ⟶ E`, for a
functor `H` that commutes with the shifts. Then so do `K ≅ K⟦-1⟧⟦1⟧ ⟶ K⟦1⟧` and
`E ≅ E⟦-1⟧⟦1⟧ ⟶ E⟦1⟧`. -/
theorem map_shiftFunctorCompIsoId_inv_comp_shift {K : C} {E : D} (t : H.obj K ⟶ E)
    (w : K⟦(-1 : ℤ)⟧ ⟶ K) (φ : E⟦(-1 : ℤ)⟧ ⟶ E)
    (h : H.map w ≫ t = (H.commShiftIso (-1 : ℤ)).hom.app K ≫ t⟦(-1 : ℤ)⟧' ≫ φ) :
    H.map ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by simp)).inv.app K ≫ w⟦(1 : ℤ)⟧') ≫
        (H.commShiftIso (1 : ℤ)).hom.app K ≫ t⟦(1 : ℤ)⟧' =
      t ≫ (shiftFunctorCompIsoId D (-1 : ℤ) 1 (by simp)).inv.app E ≫ φ⟦(1 : ℤ)⟧' := by
  have h₁ : H.map (w⟦(1 : ℤ)⟧') ≫ (H.commShiftIso (1 : ℤ)).hom.app K =
      (H.commShiftIso (1 : ℤ)).hom.app _ ≫ (H.map w)⟦(1 : ℤ)⟧' :=
    (H.commShiftIso (1 : ℤ)).hom.naturality w
  have h₂ : (H.map w)⟦(1 : ℤ)⟧' ≫ t⟦(1 : ℤ)⟧' =
      ((H.commShiftIso (-1 : ℤ)).hom.app K)⟦(1 : ℤ)⟧' ≫ t⟦(-1 : ℤ)⟧'⟦(1 : ℤ)⟧' ≫ φ⟦(1 : ℤ)⟧' := by
    rw [← Functor.map_comp, h, Functor.map_comp, Functor.map_comp]
  have h₃ : t ≫ (shiftFunctorCompIsoId D (-1 : ℤ) 1 (by simp)).inv.app E =
      (shiftFunctorCompIsoId D (-1 : ℤ) 1 (by simp)).inv.app _ ≫ t⟦(-1 : ℤ)⟧'⟦(1 : ℤ)⟧' :=
    (shiftFunctorCompIsoId D (-1 : ℤ) 1 (by simp)).inv.naturality t
  have h₄ : ((H.commShiftIso (-1 : ℤ)).inv.app K)⟦(1 : ℤ)⟧' ≫
      ((H.commShiftIso (-1 : ℤ)).hom.app K)⟦(1 : ℤ)⟧' = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id]
  rw [H.map_comp, Category.assoc, reassoc_of% h₁, h₂, H.map_shiftFunctorCompIsoId_inv_app,
    reassoc_of% h₃]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, reassoc_of% h₄]

/-- The image of `X ≅ X⟦-1⟧⟦1⟧ ⟶ X⟦1⟧`, for a morphism `ψ : X⟦-1⟧ ⟶ X`, under a functor that
commutes with the shifts. -/
theorem map_shiftFunctorCompIsoId_inv_comp_shift' {X : C} (ψ : X⟦(-1 : ℤ)⟧ ⟶ X) :
    H.map ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by simp)).inv.app X ≫ ψ⟦(1 : ℤ)⟧') =
      ((shiftFunctorCompIsoId D (-1 : ℤ) 1 (by simp)).inv.app (H.obj X) ≫
        ((H.commShiftIso (-1 : ℤ)).inv.app X ≫ H.map ψ)⟦(1 : ℤ)⟧') ≫
          (H.commShiftIso (1 : ℤ)).inv.app X := by
  have h := H.map_shiftFunctorCompIsoId_inv_comp_shift (𝟙 (H.obj X)) ψ
    ((H.commShiftIso (-1 : ℤ)).inv.app X ≫ H.map ψ) (by simp)
  rw [Functor.map_id] at h
  rw [← cancel_mono ((H.commShiftIso (1 : ℤ)).hom.app X), Category.assoc, Iso.inv_hom_id_app]
  exact (congr_arg (_ ≫ ·) (Category.comp_id _).symm).trans
    (h.trans ((Category.id_comp _).trans (Category.comp_id _).symm))

end CategoryTheory.Functor
