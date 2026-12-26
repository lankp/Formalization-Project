/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The coevaluation of an object with non-zero image

Let `F` be a monoidal functor that preserves zero morphisms.  If `X` has a dual and `F` kills the
coevaluation `𝟙 ⟶ X ⊗ Y`, then `F X = 0`.

## Main results

* `CategoryTheory.ExactPairing.isZero_obj_of_map_coevaluation_eq_zero`.
* `CategoryTheory.ExactPairing.map_eq_zero_of_comp_coevaluation_eq_zero`: if moreover every non-zero
  morphism from the unit to `F (X ⊗ Y)` splits and `F X ≠ 0`, then `F` kills the morphisms to the
  unit that compose to zero with the coevaluation.
-/

public section

namespace CategoryTheory

open Limits MonoidalCategory

/-- If a monoidal functor `F` kills the coevaluation `𝟙 ⟶ X ⊗ Y` of an object `X` with dual `Y`,
then `F X` is zero: the identity of `X` factors through the coevaluation tensored with `X`. -/
theorem ExactPairing.isZero_obj_of_map_coevaluation_eq_zero {C D : Type*} [Category* C]
    [MonoidalCategory C] [Category* D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
    (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] (h : F.map (η_ X Y) = 0) :
    IsZero (F.obj X) := by
  rw [IsZero.iff_id_eq_zero, ← F.map_id]
  have h₁ : 𝟙 X = (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom := by
    rw [ExactPairing.evaluation_coevaluation_assoc]
    simp
  have h₂ : F.map (η_ X Y ▷ X) = 0 := by
    rw [Functor.Monoidal.map_whiskerRight, h, MonoidalPreadditive.zero_whiskerRight, zero_comp,
      comp_zero]
  rw [h₁, F.map_comp, F.map_comp, h₂, zero_comp, comp_zero]

/-- Let `F` be a monoidal functor such that every non-zero morphism from the unit to `F (X ⊗ Y)` has
a retraction, where `Y` is a dual of `X` and `F X` is not zero.  Then `F` kills every morphism
`h : M ⟶ 𝟙` whose composite with the coevaluation `𝟙 ⟶ X ⊗ Y` is zero. -/
theorem ExactPairing.map_eq_zero_of_comp_coevaluation_eq_zero {C D : Type*} [Category* C]
    [Preadditive C] [MonoidalCategory C] [Category* D] [Preadditive D] [MonoidalCategory D]
    [MonoidalPreadditive D] (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.Monoidal] (X Y : C)
    [ExactPairing X Y] (hX : ¬ IsZero (F.obj X))
    (H : ∀ v : 𝟙_ D ⟶ F.obj (X ⊗ Y), v ≠ 0 → ∃ r : F.obj (X ⊗ Y) ⟶ 𝟙_ D, v ≫ r = 𝟙 _)
    {M : C} (h : M ⟶ 𝟙_ C) (h₀ : h ≫ η_ X Y = 0) : F.map h = 0 := by
  let e := Functor.Monoidal.εIso F
  obtain ⟨r, hr⟩ := H (e.hom ≫ F.map (η_ X Y)) fun hz ↦
    hX (ExactPairing.isZero_obj_of_map_coevaluation_eq_zero F X Y
      (by rw [← cancel_epi e.hom, hz, comp_zero]))
  have h₁ : F.map (η_ X Y) ≫ r = e.inv := by
    rw [← cancel_epi e.hom, ← Category.assoc, hr, Iso.hom_inv_id]
  rw [← cancel_mono e.inv, ← h₁, ← F.map_comp_assoc, h₀, F.map_zero, zero_comp, zero_comp]

end CategoryTheory
