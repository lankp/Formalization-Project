/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Multiplication by a natural number on an object

In a preadditive category, multiplication by a natural number `m` on an object `X` is the
endomorphism `m • 𝟙 X`.  Whether it vanishes, and whether it is invertible, depends only on the
isomorphism class of `X`; and on the image of an object of an `R`-linear category under an
additive functor it vanishes if `m = 0` in `R` and is invertible if `m` is a unit of `R`.

## Main results

* `CategoryTheory.Iso.nsmul_id_eq_zero_iff`, `CategoryTheory.Iso.isIso_nsmul_id_iff`: whether
  `m • 𝟙 X` vanishes, or is invertible, depends only on the isomorphism class of `X`.
* `CategoryTheory.Functor.nsmul_id_obj_eq_zero_of_natCast_eq_zero`: `m • 𝟙 (F.obj X) = 0` if
  `m = 0` in `R`.
* `CategoryTheory.Functor.isIso_nsmul_id_obj_of_isUnit_natCast`: `m • 𝟙 (F.obj X)` is invertible
  if `m` is a unit of `R`.
-/

public section

namespace CategoryTheory

variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]

namespace Iso

variable {X Y : C} (e : X ≅ Y) (m : ℕ)

include e

/-- Multiplication by `m` on `X` is conjugate to multiplication by `m` on an isomorphic object. -/
theorem nsmul_id_eq_hom_comp_nsmul_id_comp_inv : m • 𝟙 X = e.hom ≫ (m • 𝟙 Y) ≫ e.inv := by
  simp

/-- Multiplication by `m` vanishes on `X` if and only if it vanishes on an isomorphic object. -/
theorem nsmul_id_eq_zero_iff : m • 𝟙 X = 0 ↔ m • 𝟙 Y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [nsmul_id_eq_hom_comp_nsmul_id_comp_inv e.symm m, h, Limits.zero_comp, Limits.comp_zero]
  · rw [nsmul_id_eq_hom_comp_nsmul_id_comp_inv e m, h, Limits.zero_comp, Limits.comp_zero]

/-- Multiplication by `m` is invertible on `X` if and only if it is on an isomorphic object. -/
theorem isIso_nsmul_id_iff : IsIso (m • 𝟙 X) ↔ IsIso (m • 𝟙 Y) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [nsmul_id_eq_hom_comp_nsmul_id_comp_inv e.symm m]
    infer_instance
  · rw [nsmul_id_eq_hom_comp_nsmul_id_comp_inv e m]
    infer_instance

end Iso

namespace Functor

variable (F : C ⥤ D) [F.Additive] (R : Type*) [Semiring R] [Linear R C] (X : C) {m : ℕ}

/-- An additive functor sends multiplication by the image of `m` in `R` on an object of an
`R`-linear category to multiplication by `m`. -/
theorem map_natCast_smul_id (m : ℕ) : F.map ((m : R) • 𝟙 X) = m • 𝟙 (F.obj X) := by
  rw [Nat.cast_smul_eq_nsmul, F.map_nsmul, F.map_id]

/-- If `m = 0` in `R`, then multiplication by `m` vanishes on the image of every object of an
`R`-linear category under an additive functor. -/
theorem nsmul_id_obj_eq_zero_of_natCast_eq_zero (h : (m : R) = 0) : m • 𝟙 (F.obj X) = 0 := by
  rw [← F.map_natCast_smul_id R, h, zero_smul, F.map_zero]

/-- If `m` is a unit of `R`, then multiplication by `m` is invertible on the image of every
object of an `R`-linear category under an additive functor. -/
theorem isIso_nsmul_id_obj_of_isUnit_natCast (h : IsUnit (m : R)) :
    IsIso (m • 𝟙 (F.obj X)) := by
  obtain ⟨u, hu⟩ := h
  have : IsIso ((m : R) • 𝟙 X) :=
    ⟨(↑u⁻¹ : R) • 𝟙 X, by simp [← hu, Linear.comp_smul, smul_smul]⟩
  rw [← F.map_natCast_smul_id R]
  infer_instance

end Functor

end CategoryTheory
