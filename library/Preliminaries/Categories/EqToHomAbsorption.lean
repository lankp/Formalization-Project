/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/EqToHomAbsorption.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import Preliminaries.Tags.StacksAttribute

/-!
# Composition with `eqToHom` of a trivial equation

The lemma applies, as a term, also when the equation relates two objects that are only
definitionally equal. -/

@[expose] public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

/-- Composition on the left with `eqToHom` of an equation `X = X` is trivial. -/
theorem eqToHom_comp_of_refl {X Z : C} (h : X = X) (g : X ⟶ Z) : eqToHom h ≫ g = g := by
  rw [eqToHom_refl, Category.id_comp]

end CategoryTheory
