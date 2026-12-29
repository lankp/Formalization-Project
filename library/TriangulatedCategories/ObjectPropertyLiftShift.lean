/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Transformations of functors to a full subcategory and shifts

Let `P` be a property of the objects of a category `D` with a shift, stable under the shift. A
natural transformation between functors with values in the full subcategory defined by `P` is the
same as one between their composites with the inclusion into `D` (Mathlib's
`CategoryTheory.Functor.FullyFaithful.whiskeringRight`), and it commutes with the shifts if that one
does.

## Main definitions

* `CategoryTheory.ObjectProperty.homOfRestrict`: the transformation of the restrictions to full
  subcategories given by a transformation `F ⟶ G`.

## Main results

* `CategoryTheory.ObjectProperty.commShift_preimage_whiskeringRight`,
  `CategoryTheory.ObjectProperty.commShift_homOfRestrict`: they commute with the shifts.
* `CategoryTheory.ObjectProperty.isIso_homOfRestrict`: the invertibility.
-/

@[expose] public section

namespace CategoryTheory.ObjectProperty

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {P : ObjectProperty D}

/-- **The transformation `H ⟶ H'` given by a transformation `H ⋙ P.ι ⟶ H' ⋙ P.ι` commutes with the
shifts** if the latter does. -/
theorem commShift_preimage_whiskeringRight {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A]
    [P.IsStableUnderShift A] {H H' : C ⥤ P.FullSubcategory} [H.CommShift A] [H'.CommShift A]
    (τ : H ⋙ P.ι ⟶ H' ⋙ P.ι) [hτ : NatTrans.CommShift τ A] :
    NatTrans.CommShift ((P.fullyFaithfulι.whiskeringRight C).preimage τ) A :=
  NatTrans.CommShift.of_comp_faithful (G := P.ι) hτ

section Restriction

variable {E : Type u₃} [Category.{v₃} E] {Q : ObjectProperty E} {F G : E ⥤ D}
  (hF : ∀ X : Q.FullSubcategory, P (F.obj X.obj)) {H : Q.FullSubcategory ⥤ P.FullSubcategory}

/-- The transformation `F|_Q ⟶ H` of functors between full subcategories that is given by a
transformation `σ : F ⟶ G` and an isomorphism of `H` with the restriction of `G`. -/
def homOfRestrict (σ : F ⟶ G) (e : H ⋙ P.ι ≅ Q.ι ⋙ G) : P.lift (Q.ι ⋙ F) hF ⟶ H :=
  (P.fullyFaithfulι.whiskeringRight _).preimage
    ((P.liftCompιIso (Q.ι ⋙ F) hF).hom ≫ Functor.whiskerLeft Q.ι σ ≫ e.inv)

/-- The component of `homOfRestrict hF σ e` at an object `X` is $\sigma_X$ followed by the inverse
of the component of the isomorphism `e` at `X`. -/
@[simp]
theorem homOfRestrict_app_hom (σ : F ⟶ G) (e : H ⋙ P.ι ≅ Q.ι ⋙ G) (X : Q.FullSubcategory) :
    ((homOfRestrict hF σ e).app X).hom = σ.app X.obj ≫ e.inv.app X :=
  Category.id_comp _

/-- The transformation `F|_Q ⟶ H` is invertible if `σ` is invertible at the objects of `Q`. -/
theorem isIso_homOfRestrict (σ : F ⟶ G) (e : H ⋙ P.ι ≅ Q.ι ⋙ G)
    (hσ : ∀ X, Q X → IsIso (σ.app X)) : IsIso (homOfRestrict hF σ e) := by
  have h (X : Q.FullSubcategory) : IsIso ((homOfRestrict hF σ e).app X) := by
    have h₁ : IsIso (σ.app X.obj) := hσ _ X.property
    have h₂ : P.ι.map ((homOfRestrict hF σ e).app X) = σ.app X.obj ≫ e.inv.app X :=
      homOfRestrict_app_hom hF σ e X
    have h₃ : IsIso (P.ι.map ((homOfRestrict hF σ e).app X)) := by
      rw [h₂]
      infer_instance
    exact isIso_of_fully_faithful P.ι _
  exact NatIso.isIso_of_isIso_app _

/-- The transformation `F|_Q ⟶ H` commutes with the shifts if `σ` and the isomorphism of `H` with
the restriction of `G` do. -/
theorem commShift_homOfRestrict {A : Type*} [AddMonoid A] [HasShift E A] [HasShift D A]
    [P.IsStableUnderShift A] [Q.IsStableUnderShift A] [F.CommShift A] [G.CommShift A]
    [H.CommShift A] (σ : F ⟶ G) (e : H ⋙ P.ι ≅ Q.ι ⋙ G) [NatTrans.CommShift σ A]
    [NatTrans.CommShift e.hom A] : NatTrans.CommShift (homOfRestrict hF σ e) A :=
  commShift_preimage_whiskeringRight _

end Restriction

end CategoryTheory.ObjectProperty
