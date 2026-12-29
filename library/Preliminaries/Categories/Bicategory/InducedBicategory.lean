/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# Conjugation by `eqToHom` in an induced bicategory

The 2-morphism underlying a conjugate `eqToHom _ ≫ θ ≫ eqToHom _` of a 2-morphism `θ` of an
induced bicategory is the conjugate of the 2-morphism underlying `θ`.  This is the shape of the
whiskering axioms of a strict pseudofunctor into an induced bicategory.

## Main results

* `CategoryTheory.Bicategory.InducedBicategory.eqToHom_comp_comp_eqToHom_hom`.
-/

public section

namespace CategoryTheory.Bicategory.InducedBicategory

variable {B C : Type*} [Bicategory C] {F : B → C}

/-- The 2-morphism underlying `eqToHom _ ≫ θ ≫ eqToHom _` in an induced bicategory. -/
lemma eqToHom_comp_comp_eqToHom_hom {X Y : InducedBicategory C F} {k l l' k' : X ⟶ Y}
    (h : k = l) (θ : l ⟶ l') (h' : l' = k') :
    (eqToHom h ≫ θ ≫ eqToHom h').hom =
      eqToHom (congrArg Hom.hom h) ≫ θ.hom ≫ eqToHom (congrArg Hom.hom h') := by
  subst h h'
  simp

end CategoryTheory.Bicategory.InducedBicategory
