/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/CommutingSquares.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Tactic.CategoryTheory.Reassoc

/-!
# Pasting two commutative squares
-/

@[expose] public section

namespace CategoryTheory

/-- Two commutative squares with a common edge paste to a commutative square; the right-hand side is
bracketed to the right. -/
lemma square_comp' {C : Type*} [Category C] {P P' Q Q' R R' : C}
    {f : P ⟶ P'} {g : Q ⟶ Q'} {k : R ⟶ R'}
    {u : P ⟶ Q} {u' : P' ⟶ Q'} {v : Q ⟶ R} {v' : Q' ⟶ R'}
    (h₁ : f ≫ u' = u ≫ g) (h₂ : g ≫ v' = v ≫ k) :
    f ≫ u' ≫ v' = u ≫ v ≫ k := by
  rw [← Category.assoc, h₁, Category.assoc, h₂]

/-- Two commutative squares with a common edge paste to a commutative square. -/
lemma square_comp {C : Type*} [Category C] {P P' Q Q' R R' : C}
    {f : P ⟶ P'} {g : Q ⟶ Q'} {k : R ⟶ R'}
    {u : P ⟶ Q} {u' : P' ⟶ Q'} {v : Q ⟶ R} {v' : Q' ⟶ R'}
    (h₁ : f ≫ u' = u ≫ g) (h₂ : g ≫ v' = v ≫ k) :
    f ≫ u' ≫ v' = (u ≫ v) ≫ k := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- Two natural transformations agree at an object if they agree at an isomorphic one. -/
lemma NatTrans.app_eq_of_iso {C E : Type*} [Category C] [Category E] {A B : C ⥤ E}
    (α β : A ⟶ B) {Z Z' : C} (e : Z ≅ Z') (h : α.app Z' = β.app Z') :
    α.app Z = β.app Z := by
  apply (cancel_mono (B.mapIso e).hom).1
  change α.app Z ≫ B.map e.hom = β.app Z ≫ B.map e.hom
  rw [← α.naturality, ← β.naturality, h]

end CategoryTheory

end
