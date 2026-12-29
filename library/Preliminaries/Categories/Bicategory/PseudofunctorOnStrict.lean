/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-!
# The axioms of a pseudofunctor on a strict bicategory

In a strict bicategory the associators and the unitors are `eqToIso`s, so a prelax functor sends
them to `eqToHom`s.  The associativity and unit axioms of a pseudofunctor on a strict bicategory
then read as equalities of a composite of its structure isomorphisms with an `eqToHom`, the form
in which Mathlib's constructors for pseudofunctors out of a locally discrete bicategory take
them.

## Main results

* `CategoryTheory.PrelaxFunctor.map₂_associator_hom_eq_eqToHom` and its companions for the
  inverse and for the unitors: the image of an associator or a unitor of a strict bicategory.
* `CategoryTheory.Pseudofunctor.mapComp_assoc_eq_eqToHom`, `mapComp_id_left_eq_eqToHom`,
  `mapComp_id_right_eq_eqToHom`: the pseudofunctor axioms on a strict bicategory.
-/

public section

namespace CategoryTheory

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} {C : Type u₂} [Bicategory.{w₁, v₁} B] [Strict B] [Bicategory.{w₂, v₂} C]

namespace PrelaxFunctor

variable (F : PrelaxFunctor B C) {b₀ b₁ b₂ b₃ : B}

/-- A prelax functor sends an associator of a strict bicategory to an `eqToHom`. -/
lemma map₂_associator_hom_eq_eqToHom (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃) :
    F.map₂ (α_ f g h).hom = eqToHom (by rw [Strict.assoc]) := by
  rw [Strict.associator_eqToIso, eqToIso.hom, map₂_eqToHom]

/-- A prelax functor sends the inverse of an associator of a strict bicategory to an
`eqToHom`. -/
lemma map₂_associator_inv_eq_eqToHom (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃) :
    F.map₂ (α_ f g h).inv = eqToHom (by rw [Strict.assoc]) := by
  rw [Strict.associator_eqToIso, eqToIso.inv, map₂_eqToHom]

/-- A prelax functor sends a left unitor of a strict bicategory to an `eqToHom`. -/
lemma map₂_leftUnitor_hom_eq_eqToHom (f : b₀ ⟶ b₁) :
    F.map₂ (λ_ f).hom = eqToHom (by rw [Strict.id_comp]) := by
  rw [Strict.leftUnitor_eqToIso, eqToIso.hom, map₂_eqToHom]

/-- A prelax functor sends the inverse of a left unitor of a strict bicategory to an
`eqToHom`. -/
lemma map₂_leftUnitor_inv_eq_eqToHom (f : b₀ ⟶ b₁) :
    F.map₂ (λ_ f).inv = eqToHom (by rw [Strict.id_comp]) := by
  rw [Strict.leftUnitor_eqToIso, eqToIso.inv, map₂_eqToHom]

/-- A prelax functor sends a right unitor of a strict bicategory to an `eqToHom`. -/
lemma map₂_rightUnitor_hom_eq_eqToHom (f : b₀ ⟶ b₁) :
    F.map₂ (ρ_ f).hom = eqToHom (by rw [Strict.comp_id]) := by
  rw [Strict.rightUnitor_eqToIso, eqToIso.hom, map₂_eqToHom]

/-- A prelax functor sends the inverse of a right unitor of a strict bicategory to an
`eqToHom`. -/
lemma map₂_rightUnitor_inv_eq_eqToHom (f : b₀ ⟶ b₁) :
    F.map₂ (ρ_ f).inv = eqToHom (by rw [Strict.comp_id]) := by
  rw [Strict.rightUnitor_eqToIso, eqToIso.inv, map₂_eqToHom]

end PrelaxFunctor

namespace Pseudofunctor

variable (F : B ⥤ᵖ C) {b₀ b₁ b₂ b₃ : B}

/-- The associativity axiom of a pseudofunctor on a strict bicategory, with the image of the
associator written as an `eqToHom`. -/
lemma mapComp_assoc_eq_eqToHom (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃) :
    (F.mapComp (f ≫ g) h).hom ≫ (F.mapComp f g).hom ▷ F.map h ≫
        (α_ (F.map f) (F.map g) (F.map h)).hom ≫ F.map f ◁ (F.mapComp g h).inv ≫
          (F.mapComp f (g ≫ h)).inv = eqToHom (by rw [Strict.assoc]) := by
  rw [← F.map₂_associator, F.toPrelaxFunctor.map₂_associator_hom_eq_eqToHom]

/-- The left unit axiom of a pseudofunctor on a strict bicategory, with the image of the left
unitor written as an `eqToHom`. -/
lemma mapComp_id_left_eq_eqToHom (f : b₀ ⟶ b₁) :
    (F.mapComp (𝟙 b₀) f).hom ≫ (F.mapId b₀).hom ▷ F.map f ≫ (λ_ (F.map f)).hom =
      eqToHom (by rw [Strict.id_comp]) := by
  rw [← F.map₂_left_unitor, F.toPrelaxFunctor.map₂_leftUnitor_hom_eq_eqToHom]

/-- The right unit axiom of a pseudofunctor on a strict bicategory, with the image of the right
unitor written as an `eqToHom`. -/
lemma mapComp_id_right_eq_eqToHom (f : b₀ ⟶ b₁) :
    (F.mapComp f (𝟙 b₁)).hom ≫ F.map f ◁ (F.mapId b₁).hom ≫ (ρ_ (F.map f)).hom =
      eqToHom (by rw [Strict.comp_id]) := by
  rw [← F.map₂_right_unitor, F.toPrelaxFunctor.map₂_rightUnitor_hom_eq_eqToHom]

end Pseudofunctor

end CategoryTheory
