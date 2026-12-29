/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.HomCongr

/-!
# Functors bijective on the morphisms between two given objects

For a functor $F \colon C \to D$ and objects $X$, $Y$ of $C$, the bijectivity of
$\operatorname{Hom}(X, Y) \to \operatorname{Hom}(F(X), F(Y))$.

## Main results

* `CategoryTheory.Functor.map_bijective_congr`: it depends only on $F$, $X$ and $Y$ up to
  isomorphism.
* `CategoryTheory.Adjunction.map_bijective_of_isIso_unit`: it holds for a left adjoint when the unit
  of the adjunction at $Y$ is an isomorphism.

## Tags

functor, fully faithful, adjunction
-/

public section

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]

/-- The bijectivity of a functor on the morphisms between two objects depends only on the functor
and the objects up to isomorphism. -/
theorem Functor.map_bijective_congr {F G : C ⥤ D} (e : F ≅ G) {X X' Y Y' : C} (a : X ≅ X')
    (b : Y ≅ Y') : Function.Bijective (F.map : (X ⟶ Y) → _) ↔
      Function.Bijective (G.map : (X' ⟶ Y') → _) := by
  have h : (G.map : (X' ⟶ Y') → _) =
      ((F.mapIso a ≪≫ e.app X').homCongr (F.mapIso b ≪≫ e.app Y')) ∘ F.map ∘
        (a.homCongr b).symm := by
    ext f
    simp [Iso.homCongr]
  rw [h, Equiv.comp_bijective, Equiv.bijective_comp]

/-- For an adjunction $L \dashv R$ and an object $Y$ at which the unit $Y \to R(L(Y))$ is an
isomorphism, $\operatorname{Hom}(X, Y) \to \operatorname{Hom}(L(X), L(Y))$ is bijective for every
$X$. -/
theorem Adjunction.map_bijective_of_isIso_unit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (X Y : C)
    [IsIso (adj.unit.app Y)] : Function.Bijective (L.map : (X ⟶ Y) → _) := by
  rw [← Equiv.comp_bijective _ (adj.homEquiv X (L.obj Y))]
  have h : (adj.homEquiv X (L.obj Y)) ∘ L.map = (asIso (adj.unit.app Y)).homToEquiv := by
    ext f
    simp [Adjunction.homEquiv_unit]
  rw [h]
  exact Equiv.bijective _

end CategoryTheory
