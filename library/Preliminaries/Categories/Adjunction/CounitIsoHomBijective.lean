/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineDerivedBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Morphisms out of an object at which the counit is an isomorphism

## Main results

* `CategoryTheory.Adjunction.bijective_map_of_isIso_counit_app`: the right adjoint is bijective on
  the morphisms out of such an object.
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.Adjunction

variable {C C' D D' : Type*} [Category C] [Category C'] [Category D] [Category D']

/-- For an adjunction `T ⊣ E` whose counit is invertible at `X`, the functor `E` is bijective on
morphisms out of `X`: `E.map f` is the adjoint transpose of `ε_X ≫ f`. -/
theorem bijective_map_of_isIso_counit_app {T : D ⥤ C} {E : C ⥤ D} (a : T ⊣ E) (X Z : C)
    [IsIso (a.counit.app X)] : Function.Bijective (fun f : X ⟶ Z ↦ E.map f) := by
  have h : (fun f : X ⟶ Z ↦ E.map f) =
      (a.homEquiv _ _) ∘ (fun f : X ⟶ Z ↦ a.counit.app X ≫ f) := by
    funext f
    simp [Adjunction.homEquiv_unit]
  rw [h]
  exact (a.homEquiv _ _).bijective.comp ((isIso_iff_coyoneda_map_bijective _).1 inferInstance Z)

end CategoryTheory.Adjunction
