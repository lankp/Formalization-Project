/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Scalars in linear monoidal categories

In a monoidal category that is linear over a semiring `R`, multiplication by `s ∈ R` on `K ⊗ L` can
be computed in either factor.  Hence `K ⊗ L` is zero if `s` is zero on one factor and invertible on
the other.

## Main results

* `CategoryTheory.MonoidalLinear.of_smul_id`: linearity can be checked on multiples of identities.
* `CategoryTheory.MonoidalLinear.isZero_tensorObj_of_smul_id_left_eq_zero`,
  `CategoryTheory.MonoidalLinear.isZero_tensorObj_of_smul_id_right_eq_zero`.

## Tags

monoidal category, linear category
-/

public section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CategoryTheory.MonoidalLinear

/-- A preadditive monoidal category is linear if the scalars of an identity can be taken out of a
tensor product. -/
theorem of_smul_id (R : Type*) [Semiring R] {C : Type*} [Category* C] [Preadditive C]
    [Linear R C] [MonoidalCategory C] [MonoidalPreadditive C]
    (h₁ : ∀ (r : R) (X Y : C), X ◁ (r • 𝟙 Y) = r • 𝟙 (X ⊗ Y))
    (h₂ : ∀ (r : R) (X Y : C), (r • 𝟙 X) ▷ Y = r • 𝟙 (X ⊗ Y)) : MonoidalLinear R C where
  whiskerLeft_smul X Y Z r f := by
    rw [← Category.id_comp f, ← Linear.smul_comp, MonoidalCategory.whiskerLeft_comp, h₁,
      Linear.smul_comp, Category.id_comp, Category.id_comp]
  smul_whiskerRight r Y Z f X := by
    rw [← Category.id_comp f, ← Linear.smul_comp, comp_whiskerRight, h₂, Linear.smul_comp,
      Category.id_comp, Category.id_comp]

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]

/-- If `s` is zero on `K` and invertible on `L`, then `K ⊗ L = 0`. -/
theorem isZero_tensorObj_of_smul_id_left_eq_zero (s : R) {K L : C}
    (hK : s • 𝟙 K = 0) (hL : IsIso (s • 𝟙 L)) : IsZero (K ⊗ L) := by
  have h : K ◁ (s • 𝟙 L) = 0 := by
    rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, ← id_whiskerRight,
      ← MonoidalLinear.smul_whiskerRight, hK, MonoidalPreadditive.zero_whiskerRight]
  have : IsIso (0 : K ⊗ L ⟶ K ⊗ L) := h ▸ inferInstance
  exact (IsZero.iff_id_eq_zero _).2 ((IsIso.hom_inv_id (0 : K ⊗ L ⟶ K ⊗ L)).symm.trans zero_comp)

/-- If `s` is invertible on `K` and zero on `L`, then `K ⊗ L = 0`. -/
theorem isZero_tensorObj_of_smul_id_right_eq_zero (s : R) {K L : C}
    (hK : IsIso (s • 𝟙 K)) (hL : s • 𝟙 L = 0) : IsZero (K ⊗ L) := by
  have h : (s • 𝟙 K) ▷ L = 0 := by
    rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, ← whiskerLeft_id,
      ← MonoidalLinear.whiskerLeft_smul, hL, MonoidalPreadditive.whiskerLeft_zero]
  have : IsIso (0 : K ⊗ L ⟶ K ⊗ L) := h ▸ inferInstance
  exact (IsZero.iff_id_eq_zero _).2 ((IsIso.hom_inv_id (0 : K ⊗ L ⟶ K ⊗ L)).symm.trans zero_comp)

end CategoryTheory.MonoidalLinear
