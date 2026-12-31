/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Preliminaries.Categories.Monoidal.Cartesian.RestrictAction.Defs

/-!
# Restriction of an action to a subobject

If the action of a monoid object on `X` maps a subobject `U` into itself, then it restricts to an
action on `U`.

## Tags

action, subobject
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe v u

namespace CategoryTheory.ModObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

section Restrict

variable {G U X : C} [MonObj G] [ModObj G X] (j : U ⟶ X) [Mono j] (m : G ⊗ U ⟶ U)
  (h : m ≫ j = G ◁ j ≫ smul (M := G) (X := X))

/-- The inclusion of the subobject is equivariant for the restricted action. -/
theorem isModHom_restrict : letI := restrict j m h; IsModHom G j :=
  letI := restrict j m h
  ⟨h⟩

end Restrict

end CategoryTheory.ModObj
