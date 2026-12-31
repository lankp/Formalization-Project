/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/VanishingOnCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Grothendieck

/-!
# Covering families of objects of a site

## Main definitions

* `CategoryTheory.GrothendieckTopology.IsCoveringFamily`: every object has a covering by objects
  with a property `P`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {A : Type u₂} [Category.{v₂} A]

/-- The objects with the property `P` form a covering family: every object of the site has a
covering by such objects. -/
def GrothendieckTopology.IsCoveringFamily (J : GrothendieckTopology C) (P : ObjectProperty C) :
    Prop :=
  ∀ X : C, ∃ R : Presieve X, Sieve.generate R ∈ J X ∧ ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, R f → P Y

end CategoryTheory
