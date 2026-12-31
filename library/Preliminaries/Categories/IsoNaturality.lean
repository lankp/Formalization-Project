/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/IsoNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.CommSq

/-!
# Inverting the vertical isomorphisms of a commutative square
-/

@[expose] public section

namespace CategoryTheory

/-- If a square with vertical isomorphisms `e : A ≅ B` and `e' : A' ≅ B'` and horizontal edges
`f : A ⟶ A'` and `g : B ⟶ B'` commutes, so does the square with both isomorphisms inverted. This is
`CategoryTheory.CommSq.horiz_inv` as an equation. -/
lemma iso_inv_naturality {C : Type*} [Category* C]
    {A B A' B' : C} (e : A ≅ B) (e' : A' ≅ B')
    (f : A ⟶ A') (g : B ⟶ B') (h : f ≫ e'.hom = e.hom ≫ g) :
    g ≫ e'.inv = e.inv ≫ f :=
  (CommSq.horiz_inv (f := e) (i := e') ⟨h.symm⟩).w.symm

end CategoryTheory

end
