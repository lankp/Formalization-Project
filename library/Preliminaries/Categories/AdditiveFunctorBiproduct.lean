/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The image of a sum under an additive functor

## Main definitions

* `CategoryTheory.Functor.biprodObjIso`: for isomorphisms $A' \cong F(A)$ and $B' \cong F(B)$, the
  isomorphism $A' \oplus B' \cong F(A \oplus B)$.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts C] [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive]

/-- An additive functor carries the sum of $A$ and $B$ to the sum of two objects isomorphic to
$F(A)$ and $F(B)$. -/
def biprodObjIso {A B : C} {A' B' : D} (a : A' ≅ F.obj A) (b : B' ≅ F.obj B) :
    A' ⊞ B' ≅ F.obj (A ⊞ B) where
  hom := biprod.desc (a.hom ≫ F.map biprod.inl) (b.hom ≫ F.map biprod.inr)
  inv := biprod.lift (F.map biprod.fst ≫ a.inv) (F.map biprod.snd ≫ b.inv)
  hom_inv_id := by
    have h (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z) {W : D} (k : F.obj Z ⟶ W) :
        F.map f ≫ F.map g ≫ k = F.map (f ≫ g) ≫ k := by rw [F.map_comp, Category.assoc]
    refine biprod.hom_ext' _ _ ?_ ?_ <;> refine biprod.hom_ext _ _ ?_ ?_ <;> simp [h]
  inv_hom_id := by
    rw [biprod.lift_desc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, ← F.map_add, biprod.total,
      F.map_id]

/-- The image of a morphism into a sum, in terms of its two components. -/
theorem map_lift_eq_lift_comp_biprodObjIso {A B E : C} {A' B' E' : D} (a : A' ≅ F.obj A)
    (b : B' ≅ F.obj B) (e : E' ⟶ F.obj E) (s : E ⟶ A) (t : E ⟶ B) (s' : E' ⟶ A') (t' : E' ⟶ B')
    (hs : e ≫ F.map s = s' ≫ a.hom) (ht : e ≫ F.map t = t' ≫ b.hom) :
    e ≫ F.map (biprod.lift s t) = biprod.lift s' t' ≫ (biprodObjIso F a b).hom := by
  have : biprod.lift s t = s ≫ biprod.inl + t ≫ biprod.inr := by
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp
  rw [this, F.map_add, F.map_comp, F.map_comp, Preadditive.comp_add, reassoc_of% hs, reassoc_of% ht,
    biprodObjIso, biprod.lift_desc]

end CategoryTheory.Functor
