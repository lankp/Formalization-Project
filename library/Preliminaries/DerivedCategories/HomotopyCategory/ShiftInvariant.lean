/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Complexes isomorphic to their shifts

A nonzero object `A` of a preadditive category gives a nonzero object of the homotopy category of
cochain complexes that is isomorphic to its shifts: the complex with `A` in every degree and zero
differentials.

## Main results

* `HomotopyCategory.exists_iso_shift_and_not_isZero`: if `C` has a nonzero object, its homotopy
  category of cochain complexes has a nonzero object isomorphic to each of its shifts.
-/

public section

universe v u

open CategoryTheory Limits

namespace HomotopyCategory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- If `C` has a nonzero object `A`, the homotopy category of cochain complexes in `C` has a nonzero
object `P` with `P ≅ P⟦n⟧` for every `n`.  The complex with `A` in every degree and zero
differentials is an example. -/
theorem exists_iso_shift_and_not_isZero {A : C} (hA : ¬ IsZero A) :
    ∃ P : HomotopyCategory C (.up ℤ), (∀ n : ℤ, Nonempty (P ≅ P⟦n⟧)) ∧ ¬ IsZero P := by
  let K : CochainComplex C ℤ := { X := fun _ ↦ A, d := fun _ _ ↦ 0 }
  have hd (i j : ℤ) : K.d i j = 0 := rfl
  let e (n : ℤ) : K ≅ K⟦n⟧ := HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl A)
    fun i j _ ↦ by simp [hd]
  refine ⟨(quotient C _).obj K,
    fun n ↦ ⟨(quotient C _).mapIso (e n) ≪≫ ((quotient C _).commShiftIso n).app K⟩, ?_⟩
  rw [isZero_quotient_obj_iff]
  rintro ⟨h⟩
  have h₀ : 𝟙 (K.X 0) = 0 := by
    simpa [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp), hd] using h.comm 0
  exact hA ((IsZero.iff_id_eq_zero A).2 h₀)

end HomotopyCategory
