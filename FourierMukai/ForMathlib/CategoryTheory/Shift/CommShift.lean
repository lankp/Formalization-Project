/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Uniqueness of commutations with shifts

A structure `F.CommShift A` on a functor `F` is the family of its isomorphisms
`F.commShiftIso a`, so two such structures with the same isomorphisms are equal.  For shifts by
`ℤ` the isomorphism of degree `1` determines the structure.

## Main results

* `CategoryTheory.Functor.CommShift.ext`: a `CommShift` structure is determined by its
  isomorphisms.
* `CategoryTheory.Functor.CommShift.isoAdd'_left_injective`: when the shift by `b` on the
  target is faithful, the isomorphism in degree `a + b` and that in degree `b` determine that in
  degree `a`.
* `CategoryTheory.Functor.CommShift.ext_of_one`: a `CommShift` structure for shifts by `ℤ` is
  determined by its isomorphism in degree `1`.
-/

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]

namespace Functor.CommShift

variable {F : C ⥤ D}

/-- Two commutations of a functor with the shifts are equal if their isomorphisms are. -/
protected lemma ext {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A]
    {i₁ i₂ : F.CommShift A} (h : ∀ a : A, i₁.commShiftIso a = i₂.commShiftIso a) : i₁ = i₂ := by
  cases i₁
  cases i₂
  congr 1
  funext a
  exact h a

/-- When the shift by `b` on the target is faithful (for instance for shifts by a group), the
commutation isomorphism of degree `c = a + b` built from those of degrees `a` and `b` determines
that of degree `a`. -/
lemma isoAdd'_left_injective {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A] {a b c : A}
    [(shiftFunctor D b).Faithful] (h : a + b = c)
    (e₂ : shiftFunctor C b ⋙ F ≅ F ⋙ shiftFunctor D b) :
    Function.Injective fun e₁ : shiftFunctor C a ⋙ F ≅ F ⋙ shiftFunctor D a ↦
      isoAdd' h e₁ e₂ := by
  intro e₁ e₁' he
  ext X
  have hX := congr(($he).hom.app X)
  simp only [isoAdd'_hom_app] at hX
  rw [cancel_epi, cancel_epi, cancel_mono] at hX
  exact (shiftFunctor D b).map_injective hX

/-- A commutation of a functor with the shifts by `ℤ` is determined by its isomorphism in
degree `1`. -/
lemma ext_of_one [HasShift C ℤ] [HasShift D ℤ] {i₁ i₂ : F.CommShift ℤ}
    (h : i₁.commShiftIso 1 = i₂.commShiftIso 1) : i₁ = i₂ := by
  refine CommShift.ext fun n ↦ ?_
  induction n with
  | zero => exact i₁.commShiftIso_zero.trans i₂.commShiftIso_zero.symm
  | succ n ih => rw [i₁.commShiftIso_add, i₂.commShiftIso_add, ih, h]
  | pred n ih =>
    refine isoAdd'_left_injective (sub_add_cancel (-(n : ℤ)) 1) (i₁.commShiftIso 1) ?_
    have h₁ := letI := i₁; F.commShiftIso_add' (sub_add_cancel (-(n : ℤ)) 1)
    have h₂ := letI := i₂; F.commShiftIso_add' (sub_add_cancel (-(n : ℤ)) 1)
    exact h₁.symm.trans (ih.trans (h₂.trans (by rw [h])))

end Functor.CommShift

end CategoryTheory
