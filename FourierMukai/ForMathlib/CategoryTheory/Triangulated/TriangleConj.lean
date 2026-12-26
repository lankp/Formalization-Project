/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Replacing the outer vertices of a distinguished triangle

Given a triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` and isomorphisms `X₁ ≅ A`, `X₃ ≅ B`, the triangle
`A ⟶ X₂ ⟶ B ⟶ A⟦1⟧` obtained by composing with them is isomorphic to the given one, so it is
distinguished when the given one is.

## Main definitions

* `CategoryTheory.Pretriangulated.Triangle.conj`: the triangle `A ⟶ X₂ ⟶ B ⟶ A⟦1⟧`.

## Main results

* `CategoryTheory.Pretriangulated.conj_distinguished`.
-/

@[expose] public section

open CategoryTheory Category Limits

namespace CategoryTheory.Pretriangulated

variable {C : Type*} [Category* C] [HasShift C ℤ]

/-- The triangle `A ⟶ X₂ ⟶ B ⟶ A⟦1⟧` obtained from a triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` and
isomorphisms `X₁ ≅ A` and `X₃ ≅ B`. -/
@[simps!]
def Triangle.conj (T : Triangle C) {A B : C} (e₁ : T.obj₁ ≅ A) (e₃ : T.obj₃ ≅ B) : Triangle C :=
  Triangle.mk (e₁.inv ≫ T.mor₁) (T.mor₂ ≫ e₃.hom) (e₃.inv ≫ T.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧')

/-- The triangle `T.conj e₁ e₃` is isomorphic to `T`. -/
@[simps!]
def Triangle.conjIso (T : Triangle C) {A B : C} (e₁ : T.obj₁ ≅ A) (e₃ : T.obj₃ ≅ B) :
    T.conj e₁ e₃ ≅ T :=
  Triangle.isoMk _ _ e₁.symm (Iso.refl _) e₃.symm (comp_id _)
    ((assoc _ _ _).trans ((congrArg (T.mor₂ ≫ ·) e₃.hom_inv_id).trans
      ((comp_id _).trans (id_comp _).symm)))
    (by simp [Triangle.conj, ← Functor.map_comp])

variable [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Replacing the outer vertices of a distinguished triangle by isomorphic objects gives a
distinguished triangle. -/
lemma conj_distinguished (T : Triangle C) (hT : T ∈ distTriang C) {A B : C} (e₁ : T.obj₁ ≅ A)
    (e₃ : T.obj₃ ≅ B) : T.conj e₁ e₃ ∈ distTriang C :=
  isomorphic_distinguished _ hT _ (T.conjIso e₁ e₃)

end CategoryTheory.Pretriangulated
