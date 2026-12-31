/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Translation by a global point of a group object

## Main definitions

* `CategoryTheory.ModObj.translate`: the endomorphism of `X` given by a global point of a monoid
  object that acts on `X`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe v u

namespace CategoryTheory.ModObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

section MonObj

variable {G : C} [MonObj G] {X Y : C} [ModObj G X] [ModObj G Y]

variable (X) in
/-- The translation of `X` by a global point `t` of a monoid object `G` that acts on `X`: on points
it sends `x` to `t • x`. -/
def translate (t : 𝟙_ C ⟶ G) : X ⟶ X :=
  (toUnit X ≫ t) • 𝟙 X

end MonObj

end CategoryTheory.ModObj
