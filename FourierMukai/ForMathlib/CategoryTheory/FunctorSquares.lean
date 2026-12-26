/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.Tactic.CategoryTheory.Reassoc

/-!
# Pasting a commutative square with the image of one under a functor

## Main results

* `CategoryTheory.Functor.comp_map_eq_of_squares`: the naturality square of a composite whose second
  factor is the image of a morphism under a functor.
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]

/-- If `β` and `β'` commute with `x` and `F u`, and `v` and `v'` commute with `u` and `z`, then the
composites `β ≫ F v` and `β' ≫ F v'` commute with `x` and `F z`. -/
theorem comp_map_eq_of_squares (F : C ⥤ D) {a a' : D} {b b' c c' : C} {x : a ⟶ a'}
    {β : a ⟶ F.obj b} {β' : a' ⟶ F.obj b'} {u : b ⟶ b'} {v : b ⟶ c} {v' : b' ⟶ c'} {z : c ⟶ c'}
    (h₁ : x ≫ β' = β ≫ F.map u) (h₂ : u ≫ v' = v ≫ z) :
    x ≫ β' ≫ F.map v' = (β ≫ F.map v) ≫ F.map z := by
  rw [reassoc_of% h₁, ← F.map_comp, h₂, F.map_comp, Category.assoc]

end CategoryTheory.Functor
