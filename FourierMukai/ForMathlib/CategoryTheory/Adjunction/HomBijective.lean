/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Composition with the unit and the counit of an adjunction

For an adjunction `T ⊣ R`, composition with the unit is bijective on the morphisms on which `T` is
bijective, and composition with the counit is bijective on the morphisms `T A ⟶ T R B` if `T` is
bijective on the morphisms `A ⟶ R B`.

## Main results

* `CategoryTheory.Adjunction.bijective_comp_unit_app_of_bijective_map`: the unit.
* `CategoryTheory.Adjunction.bijective_comp_counit_app_of_bijective_map`: the counit.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {T : C ⥤ D} {R : D ⥤ C}

/-- For an adjunction `T ⊣ R`, if `Hom(ω, A) ⟶ Hom(T ω, T A)` is bijective, so is the composition
`Hom(ω, A) ⟶ Hom(ω, R T A)` with the unit. -/
theorem bijective_comp_unit_app_of_bijective_map (adj : T ⊣ R) {ω A : C}
    (h : Function.Bijective fun a : ω ⟶ A ↦ T.map a) :
    Function.Bijective fun a : ω ⟶ A ↦ a ≫ adj.unit.app A := by
  have : (fun a : ω ⟶ A ↦ a ≫ adj.unit.app A) =
      adj.homEquiv ω (T.obj A) ∘ fun a : ω ⟶ A ↦ T.map a := by
    funext a
    simp [Adjunction.homEquiv_unit]
  rw [this]
  exact (adj.homEquiv ω (T.obj A)).bijective.comp h

/-- For an adjunction `T ⊣ R`, if `Hom(A, R B) ⟶ Hom(T A, T R B)` is bijective, so is the
composition `Hom(T A, T R B) ⟶ Hom(T A, B)` with the counit. -/
theorem bijective_comp_counit_app_of_bijective_map (adj : T ⊣ R) {A : C} {B : D}
    (h : Function.Bijective fun a : A ⟶ R.obj B ↦ T.map a) :
    Function.Bijective fun g : T.obj A ⟶ T.obj (R.obj B) ↦ g ≫ adj.counit.app B := by
  refine (Function.Bijective.of_comp_iff _ h).1 ?_
  have : (fun g : T.obj A ⟶ T.obj (R.obj B) ↦ g ≫ adj.counit.app B) ∘
      (fun a : A ⟶ R.obj B ↦ T.map a) = (adj.homEquiv A B).symm := by
    funext a
    simp [Adjunction.homEquiv_counit]
  rw [this]
  exact (adj.homEquiv A B).symm.bijective

end CategoryTheory.Adjunction
