/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Restriction of an action to a subobject

## Main definitions

* `CategoryTheory.ModObj.restrict`: the restricted action.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe v u

namespace CategoryTheory.ModObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

section Restrict

variable {G U X : C} [MonObj G] [ModObj G X] (j : U ⟶ X) [Mono j] (m : G ⊗ U ⟶ U)
  (h : m ≫ j = G ◁ j ≫ smul (M := G) (X := X))

/-- The restriction of an action on `X` to a subobject `U` that the action maps into itself. -/
@[implicit_reducible]
def restrict : ModObj G U where
  smul := m
  one_smul := by
    rw [← cancel_mono j]
    have h1 := ModObj.one_smul (M := G) (X := X)
    change (η ▷ U ≫ m) ≫ j = (λ_ U).hom ≫ j
    rw [Category.assoc, h, ← whisker_exchange_assoc]
    exact (congrArg (𝟙_ C ◁ j ≫ ·) h1).trans (leftUnitor_naturality j)
  mul_smul := by
    rw [← cancel_mono j]
    have h1 := ModObj.mul_smul (M := G) (X := X)
    change (μ ▷ U ≫ m) ≫ j = ((α_ G G U).hom ≫ G ◁ m ≫ m) ≫ j
    simp only [Category.assoc]
    rw [h, ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc,
      ← associator_naturality_right_assoc]
    exact congrArg ((G ⊗ G) ◁ j ≫ ·) h1

end Restrict

end CategoryTheory.ModObj
