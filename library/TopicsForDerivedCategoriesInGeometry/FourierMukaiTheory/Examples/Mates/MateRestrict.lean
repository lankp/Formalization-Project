/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.MateRestrict

/-!
# Mates and full subcategories: the subcategories of all objects

The compatibility of mates with restriction to full subcategories, applied to the subcategories of
all objects.

## Main results

* `DCAG.Examples.mateEquiv_resTwoCell_top`: non-vacuity of `mateEquiv_resTwoCell`: the
  subcategories of all objects.
-/

public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace DCAG.Examples

open DCAG.Mates
open DCAG.CategoricalPreliminaries
open CategoryTheory CategoryTheory.Functor

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄} [Category.{v₁} A]
  [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]

/-- Non-vacuity of `mateEquiv_resTwoCell`: the subcategories of all objects. -/
theorem mateEquiv_resTwoCell_top {G : A ⥤ C} {H : B ⥤ D} {L₁ : A ⥤ B} {R₁ : B ⥤ A}
    {L₂ : C ⥤ D} {R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : G ⋙ L₂ ⟶ L₁ ⋙ H) :
    mateEquiv (resAdj (PA := ⊤) (PB := ⊤) adj₁ (fun _ _ ↦ trivial) (fun _ _ ↦ trivial))
        (resAdj (PA := ⊤) (PB := ⊤) adj₂ (fun _ _ ↦ trivial) (fun _ _ ↦ trivial))
        (resTwoCell α (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
          (fun _ _ ↦ trivial)) =
      resTwoCell (mateEquiv adj₁ adj₂ α) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
        (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) :=
  mateEquiv_resTwoCell adj₁ adj₂ α _ _ _ _ _ _

end DCAG.Examples
