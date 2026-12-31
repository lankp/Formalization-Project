/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Preliminaries.Categories.Monoidal.Cartesian.Translation.Defs

/-!
# Translation by a global point of a group object

An action of a group object `G` on an object `X` of a category with finite products gives an
action of the group of global points of `G` on `X` by automorphisms.

## Main definitions

* `CategoryTheory.ModObj.translateIso`: for a group object, the same as an automorphism.

## Tags

group object, action, translation
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe v u

namespace CategoryTheory.ModObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

section MonObj

variable {G : C} [MonObj G] {X Y : C} [ModObj G X] [ModObj G Y]

theorem comp_translate {Z : C} (x : Z ⟶ X) (t : 𝟙_ C ⟶ G) :
    x ≫ translate X t = (toUnit Z ≫ t) • x := by
  rw [translate, comp_smul, Category.comp_id, comp_toUnit_assoc]

/-- The translation by `t` is the action restricted to the point `t`. -/
@[reassoc]
theorem lift_smul (t : 𝟙_ C ⟶ G) :
    lift (toUnit X ≫ t) (𝟙 X) ≫ smul (M := G) (X := X) = translate X t :=
  rfl

@[simp]
theorem translate_one : translate X (1 : 𝟙_ C ⟶ G) = 𝟙 X := by
  rw [translate, MonObj.comp_one, _root_.one_smul]

theorem translate_mul (s t : 𝟙_ C ⟶ G) :
    translate X (s * t) = translate X t ≫ translate X s := by
  rw [comp_translate, translate, translate, MonObj.comp_mul,
    SemigroupAction.mul_smul]

/-- A morphism that is equivariant for the actions commutes with the translations. -/
@[reassoc]
theorem translate_comp (f : X ⟶ Y) [IsModHom G f] (t : 𝟙_ C ⟶ G) :
    translate X t ≫ f = f ≫ translate Y t := by
  rw [comp_translate, translate, IsModHom.map_smul, Category.id_comp]

end MonObj

section GrpObj

variable {G : C} [GrpObj G] (X : C) [ModObj G X]

/-- The translation of `X` by a global point of a group object `G` that acts on `X`, as an
automorphism. -/
@[simps]
def translateIso (t : 𝟙_ C ⟶ G) : X ≅ X where
  hom := translate X t
  inv := translate X t⁻¹
  hom_inv_id := by rw [← translate_mul, inv_mul_cancel, translate_one]
  inv_hom_id := by rw [← translate_mul, mul_inv_cancel, translate_one]

instance (t : 𝟙_ C ⟶ G) : IsIso (translate X t) :=
  (translateIso X t).isIso_hom

end GrpObj

end CategoryTheory.ModObj
