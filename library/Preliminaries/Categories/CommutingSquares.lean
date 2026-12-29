/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/CommutingSquares.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Tactic.CategoryTheory.Reassoc

/-!
# Gluing two commuting squares along a shared edge

Two commuting squares which share an edge glue to a commuting square. The two lemmas here
differ only in how the composite of the two edges away from the shared one is bracketed, which
is what makes each usable without a reassociation at the point of use.

## Main results

* `CategoryTheory.square_comp'`: the gluing with the composite bracketed to the right.
* `CategoryTheory.square_comp`: the gluing with the composite bracketed to the left.
* `CategoryTheory.map_comp_naturality`, `CategoryTheory.comp_symm_naturality`,
  `CategoryTheory.naturality_transport`, `CategoryTheory.NatTrans.app_eq_of_iso`: naturality
  squares stated with every object and morphism a variable, so that each is applied by one
  unification.
-/

@[expose] public section

namespace CategoryTheory

/-- Two commuting squares sharing an edge glue to a commuting square, with the composite of
the two bottom edges bracketed to the right. -/
lemma square_comp' {C : Type*} [Category C] {P P' Q Q' R R' : C}
    {f : P ⟶ P'} {g : Q ⟶ Q'} {k : R ⟶ R'}
    {u : P ⟶ Q} {u' : P' ⟶ Q'} {v : Q ⟶ R} {v' : Q' ⟶ R'}
    (h₁ : f ≫ u' = u ≫ g) (h₂ : g ≫ v' = v ≫ k) :
    f ≫ u' ≫ v' = u ≫ v ≫ k := by
  rw [← Category.assoc, h₁, Category.assoc, h₂]

/-- Two commuting squares sharing an edge glue to a commuting square, with the composite of
the two bottom edges bracketed to the left. -/
lemma square_comp {C : Type*} [Category C] {P P' Q Q' R R' : C}
    {f : P ⟶ P'} {g : Q ⟶ Q'} {k : R ⟶ R'}
    {u : P ⟶ Q} {u' : P' ⟶ Q'} {v : Q ⟶ R} {v' : Q' ⟶ R'}
    (h₁ : f ≫ u' = u ≫ g) (h₂ : g ≫ v' = v ≫ k) :
    f ≫ u' ≫ v' = (u ≫ v) ≫ k := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- Two natural transformations agree at an object as soon as they agree at an isomorphic one:
the isomorphism of objects is carried across by naturality. -/
lemma NatTrans.app_eq_of_iso {C E : Type*} [Category C] [Category E] {A B : C ⥤ E}
    (α β : A ⟶ B) {Z Z' : C} (e : Z ≅ Z') (h : α.app Z' = β.app Z') :
    α.app Z = β.app Z := by
  apply (cancel_mono (B.mapIso e).hom).1
  change α.app Z ≫ B.map e.hom = β.app Z ≫ B.map e.hom
  rw [← α.naturality, ← β.naturality, h]

end CategoryTheory

end
