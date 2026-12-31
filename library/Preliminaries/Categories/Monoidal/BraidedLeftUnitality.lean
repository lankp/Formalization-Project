/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/BraidedLeftUnitality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The unit laws of a braided tensorator

For a functor `F : C ⥤ D` of braided monoidal categories with a unit comparison `𝟙_ D ≅ F(𝟙_ C)` and
a tensorator `F X ⊗ F Y ≅ F (X ⊗ Y)` that carries the braiding of `C` to that of `D`, the right unit
law implies the left one. -/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace DCAG.CategoryTheory.Monoidal

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D)

/-- If the tensorator `μIso` carries the braiding of `C` to that of `D`, the right unit law of
`CategoryTheory.Functor.CoreMonoidal` implies the left one. -/
theorem left_unitality_of_braided
    (εIso : 𝟙_ D ≅ F.obj (𝟙_ C))
    (μIso : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (hbraid : ∀ X Y : C, (μIso X Y).hom ≫ F.map (β_ X Y).hom =
      (β_ (F.obj X) (F.obj Y)).hom ≫ (μIso Y X).hom)
    (hright : ∀ X : C, (ρ_ (F.obj X)).hom =
      F.obj X ◁ εIso.hom ≫ (μIso X (𝟙_ C)).hom ≫ F.map (ρ_ X).hom)
    (X : C) :
    (λ_ (F.obj X)).hom =
      εIso.hom ▷ F.obj X ≫ (μIso (𝟙_ C) X).hom ≫ F.map (λ_ X).hom := by
  rw [← braiding_rightUnitor X, Functor.map_comp,
    ← Category.assoc ((μIso (𝟙_ C) X).hom), hbraid, Category.assoc,
    BraidedCategory.braiding_naturality_left_assoc, ← hright, braiding_rightUnitor]

end DCAG.CategoryTheory.Monoidal

end
