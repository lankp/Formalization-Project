/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.CategoryTheory.Monoidal.InvertibleObjectFunctor

/-!
# Fully faithful functors and invertible objects

A fully faithful functor that carries tensor products to tensor products and the unit to the unit,
object by object, preserves invertible objects, and reflects them when its essential image contains
the invertible objects of the target.

## Main results

* `CategoryTheory.MonoidalCategory.isInvertible_obj_iff_of_tensorIso`

## References

* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
-/

public section

namespace CategoryTheory.MonoidalCategory

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]

/-- Let `F` be a fully faithful functor with isomorphisms `F Y ⊗ F Z ≅ F (Y ⊗ Z)` and
`𝟙 ≅ F 𝟙`, neither natural nor coherent, whose essential image contains every invertible object.
Then `F X` is invertible if and only if `X` is. -/
theorem isInvertible_obj_iff_of_tensorIso (F : C ⥤ D) (hF : F.FullyFaithful)
    (ε : 𝟙_ D ≅ F.obj (𝟙_ C)) (μ : ∀ Y Z : C, F.obj Y ⊗ F.obj Z ≅ F.obj (Y ⊗ Z))
    (hess : ∀ L : D, IsInvertible L → F.essImage L) (X : C) :
    IsInvertible (F.obj X) ↔ IsInvertible X := by
  refine ⟨fun ⟨h⟩ ↦ ?_, fun h ↦ h.mapOfTensorIsos F ε μ⟩
  obtain ⟨Z, ⟨e⟩⟩ := hess h.inv ⟨⟨F.obj X, h.isoRight, h.isoLeft⟩⟩
  exact ⟨⟨Z,
    hF.preimageIso ((μ X Z).symm ≪≫ whiskerLeftIso _ e ≪≫ h.isoLeft ≪≫ ε),
    hF.preimageIso ((μ Z X).symm ≪≫ whiskerRightIso e _ ≪≫ h.isoRight ≪≫ ε)⟩⟩

end CategoryTheory.MonoidalCategory
