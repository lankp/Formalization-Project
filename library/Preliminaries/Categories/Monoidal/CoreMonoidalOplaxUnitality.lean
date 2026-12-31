/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/CoreMonoidalOplaxUnitality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The unit laws of a tensorator, inverted

`CategoryTheory.Functor.CoreMonoidal` states its unit laws for the unitors and the tensorator, and
the constructor `CategoryTheory.Functor.CoreMonoidal.mk'` for their inverses. The first form implies
the second. -/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace DCAG.CategoryTheory.Monoidal

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (F : C ⥤ D) (εIso : 𝟙_ D ≅ F.obj (𝟙_ C))
  (μIso : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))

/-- The inverse of an isomorphism that is a composite of three isomorphisms. -/
private theorem inv_eq_of_hom_eq_comp_comp {E : Type u₂} [Category.{v₂} E] {A B C' G : E}
    (f : A ≅ G) (a : A ≅ B) (b : B ≅ C') (c : C' ≅ G) (h : f.hom = a.hom ≫ b.hom ≫ c.hom) :
    f.inv = c.inv ≫ b.inv ≫ a.inv :=
  (congrArg Iso.inv (Iso.ext h : f = a ≪≫ b ≪≫ c)).trans (Category.assoc _ _ _)

/-- The left unit law of `CategoryTheory.Functor.CoreMonoidal`, inverted. -/
theorem oplax_left_unitality_of_hom {X : C}
    (h : (λ_ (F.obj X)).hom =
      εIso.hom ▷ F.obj X ≫ (μIso (𝟙_ C) X).hom ≫ F.map (λ_ X).hom) :
    (λ_ (F.obj X)).inv =
      F.map (λ_ X).inv ≫ (μIso (𝟙_ C) X).inv ≫ εIso.inv ▷ F.obj X :=
  inv_eq_of_hom_eq_comp_comp _ (whiskerRightIso εIso _) _ (F.mapIso _) h

/-- The right unit law of `CategoryTheory.Functor.CoreMonoidal`, inverted. -/
theorem oplax_right_unitality_of_hom {X : C}
    (h : (ρ_ (F.obj X)).hom =
      F.obj X ◁ εIso.hom ≫ (μIso X (𝟙_ C)).hom ≫ F.map (ρ_ X).hom) :
    (ρ_ (F.obj X)).inv =
      F.map (ρ_ X).inv ≫ (μIso X (𝟙_ C)).inv ≫ F.obj X ◁ εIso.inv :=
  inv_eq_of_hom_eq_comp_comp _ (whiskerLeftIso _ εIso) _ (F.mapIso _) h

end DCAG.CategoryTheory.Monoidal

end
