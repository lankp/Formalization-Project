/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/Quotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Quotient

/-!
# Adjunctions between quotient categories

Let `r` and `s` be relations on the morphisms of `C` and `D`, and let `L ⊣ R` be an adjunction
between `C` and `D`. If both functors descend to functors `L'` and `R'` between the quotient
categories, then `L' ⊣ R'`. -/

@[expose] public section

namespace CategoryTheory.Quotient

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable (r : HomRel C) (s : HomRel D) {L : C ⥤ D} {R : D ⥤ C}

/-- An adjunction descends to the lifts of its two functors to the quotient categories. -/
def adjunctionLift (adj : L ⊣ R)
    (hL : ∀ (x y : C) (f₁ f₂ : x ⟶ y), r f₁ f₂ →
      (L ⋙ functor s).map f₁ = (L ⋙ functor s).map f₂)
    (hR : ∀ (x y : D) (f₁ f₂ : x ⟶ y), s f₁ f₂ →
      (R ⋙ functor r).map f₁ = (R ⋙ functor r).map f₂) :
    lift r (L ⋙ functor s) hL ⊣ lift s (R ⋙ functor r) hR where
  unit := natTransLift r
    { app := fun X ↦ (functor r).map (adj.unit.app X)
      naturality := fun X Y f ↦ by
        change (functor r).map f ≫ (functor r).map (adj.unit.app Y) =
          (functor r).map (adj.unit.app X) ≫ (functor r).map (R.map (L.map f))
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (functor r).map (adj.unit.naturality f) }
  counit := natTransLift s
    { app := fun Y ↦ (functor s).map (adj.counit.app Y)
      naturality := fun X Y f ↦ by
        change (functor s).map (L.map (R.map f)) ≫ (functor s).map (adj.counit.app Y) =
          (functor s).map (adj.counit.app X) ≫ (functor s).map f
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (functor s).map (adj.counit.naturality f) }
  left_triangle_components := by
    rintro ⟨X⟩
    change (functor s).map (L.map (adj.unit.app X)) ≫
      (functor s).map (adj.counit.app (L.obj X)) = _
    rw [← Functor.map_comp, adj.left_triangle_components X]
    exact (functor s).map_id _
  right_triangle_components := by
    rintro ⟨Y⟩
    change (functor r).map (adj.unit.app (R.obj Y)) ≫
      (functor r).map (R.map (adj.counit.app Y)) = _
    rw [← Functor.map_comp, adj.right_triangle_components Y]
    exact (functor r).map_id _

/-- If `L ⊣ R` and both functors are compatible, up to natural isomorphism, with functors `L'` and
`R'` between the quotient categories, then `L' ⊣ R'`. -/
def adjunctionOfSquares {L' : Quotient r ⥤ Quotient s} {R' : Quotient s ⥤ Quotient r}
    (adj : L ⊣ R) (α : L ⋙ functor s ≅ functor r ⋙ L')
    (β : R ⋙ functor r ≅ functor s ⋙ R') : L' ⊣ R' := by
  have hL : ∀ (x y : C) (f₁ f₂ : x ⟶ y), r f₁ f₂ →
      (L ⋙ functor s).map f₁ = (L ⋙ functor s).map f₂ := by
    intro x y f₁ f₂ h
    rw [← NatIso.naturality_2 α f₁, ← NatIso.naturality_2 α f₂, Functor.comp_map,
      Functor.comp_map, Quotient.sound r h]
  have hR : ∀ (x y : D) (f₁ f₂ : x ⟶ y), s f₁ f₂ →
      (R ⋙ functor r).map f₁ = (R ⋙ functor r).map f₂ := by
    intro x y f₁ f₂ h
    rw [← NatIso.naturality_2 β f₁, ← NatIso.naturality_2 β f₂, Functor.comp_map,
      Functor.comp_map, Quotient.sound s h]
  exact ((adjunctionLift r s adj hL hR).ofNatIsoLeft
      (natIsoLift r (eqToIso (lift_spec r (L ⋙ functor s) hL) ≪≫ α))).ofNatIsoRight
    (natIsoLift s (eqToIso (lift_spec s (R ⋙ functor r) hR) ≪≫ β))

end CategoryTheory.Quotient

end
