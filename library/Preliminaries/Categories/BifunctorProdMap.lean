/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/BifunctorProdMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# A bifunctor applied to a pair of morphisms

A bifunctor `B : C₁ × C₂ ⥤ C₃` applied to a pair of composites splits as a composite in which each
factor moves one of the components. The relative cup products of [Stacks, Tag 0B68] and [Stacks, Tag
0B6C] are computed with these rules. -/

@[expose] public section

open scoped CategoryTheory.Prod

namespace CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

/-! ### Splitting the image of a pair of morphisms -/

section Bifunctor

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] (B : C₁ × C₂ ⥤ C₃)

/-- A composition in the first factor of a bifunctor splits off. -/
lemma bifunctor_map_comp_left {P P' P'' : C₁} {Q Q' : C₂} (x : P ⟶ P') (y : P' ⟶ P'')
    (z : Q ⟶ Q') :
    B.map ((x ≫ y) ×ₘ z) = B.map (x ×ₘ 𝟙 Q) ≫ B.map (y ×ₘ z) := by
  rw [← B.map_comp, prod_comp, Category.id_comp]

/-- A composition in the second factor of a bifunctor splits off. -/
lemma bifunctor_map_comp_right {P P' : C₁} {Q Q' Q'' : C₂} (x : P ⟶ P') (y : Q ⟶ Q')
    (z : Q' ⟶ Q'') :
    B.map (x ×ₘ (y ≫ z)) = B.map (𝟙 P ×ₘ y) ≫ B.map (x ×ₘ z) := by
  rw [← B.map_comp, prod_comp, Category.id_comp]

/-- A composition in both factors of a bifunctor splits. -/
lemma bifunctor_map_comp_both {P P' P'' : C₁} {Q Q' Q'' : C₂} (x : P ⟶ P') (y : P' ⟶ P'')
    (z : Q ⟶ Q') (w : Q' ⟶ Q'') :
    B.map ((x ≫ y) ×ₘ (z ≫ w)) = B.map (x ×ₘ z) ≫ B.map (y ×ₘ w) := by
  rw [← B.map_comp, prod_comp]

end Bifunctor

/-! ### Naturality of a comparison of two bifunctors -/

section Comparison

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] {L : C ⥤ D}
  (A : C × C ⥤ C) (B : D × D ⥤ D) (α : A ⋙ L ⟶ L.prod L ⋙ B)

/-- Naturality of a comparison `α` of a bifunctor `A` on the source with a bifunctor `B` on the
target, in both variables. -/
lemma bifunctor_comparison_naturality {P Q P' Q' : C} (u : P ⟶ P') (v : Q ⟶ Q') :
    L.map (A.map (u ×ₘ v)) ≫ α.app (P', Q') = α.app (P, Q) ≫ B.map (L.map u ×ₘ L.map v) :=
  α.naturality (u ×ₘ v)

end Comparison

/-- The uncurried functor of `F : C ⥤ D ⥤ E` sends `φ ×ₘ 𝟙 B` to `(F.map φ).app B`. -/
theorem uncurry_map_mkHom_id {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D ⥤ E) {A A' : C} (φ : A ⟶ A') (B : D) :
    (Functor.uncurry.obj F).map (φ ×ₘ 𝟙 B) = (F.map φ).app B := by
  simp [Functor.uncurry]

end CategoryTheory

end
