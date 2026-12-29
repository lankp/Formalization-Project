/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Morphisms whose cone lies in a triangulated subcategory

Let `P` be a triangulated subcategory of a pretriangulated category, closed under isomorphisms.  If
the cone of a morphism lies in `P`, then its source lies in `P` if and only if its target does.

## Main results

* `CategoryTheory.ObjectProperty.prop_iff_of_trW`: this equivalence.

## Tags

triangulated subcategory, cone
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

/-- If the cone of `φ : E ⟶ F` lies in a triangulated subcategory `P`, then `E` lies in `P` if and
only if `F` does. -/
theorem prop_iff_of_trW {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] {E F : C} {φ : E ⟶ F}
    (h : P.trW φ) : P E ↔ P F := by
  obtain ⟨Z, g, δ, hT, hZ⟩ := P.trW_iff φ |>.1 h
  exact ⟨fun hE ↦ P.ext_of_isTriangulatedClosed₂ _ hT hE hZ,
    fun hF ↦ P.ext_of_isTriangulatedClosed₁ _ hT hF hZ⟩

end CategoryTheory.ObjectProperty
