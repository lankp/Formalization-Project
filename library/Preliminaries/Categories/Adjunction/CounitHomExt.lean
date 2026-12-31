/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/CounitHomExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Morphisms into a right adjoint are determined by their transposes
-/

@[expose] public section

open CategoryTheory

namespace DCAG.Adjunction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C}

/-- Two morphisms into `R.obj Y` are equal if their transposes along `L ⊣ R` are. -/
theorem hom_ext_of_map_comp_counit (adj : L ⊣ R) {X : C} {Y : D} {g g' : X ⟶ R.obj Y}
    (h : L.map g ≫ adj.counit.app Y = L.map g' ≫ adj.counit.app Y) : g = g' :=
  (adj.homEquiv X Y).symm.injective
    (by rwa [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit])

end DCAG.Adjunction
