/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.LocalizingSubcategory

/-!
# Verdier localizations restricted to a localizing subcategory

Let `L : C ⥤ D` be the Verdier localization of a triangulated category at a triangulated subcategory
`B`, and `A` a left `B`-localizing triangulated subcategory of `C`: every morphism from an object of
`A` to an object of `B` factors through an object of `A ⊓ B`.  Then `L` restricts to the Verdier
localization of `A` at `A ⊓ B`, with values in the objects of `D` isomorphic to an object of `L(A)`.

## Main results

* `CategoryTheory.ObjectProperty.isLocalization_lift_ι_comp`: the statement above.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (A B : ObjectProperty C) [A.IsTriangulated] [B.IsTriangulated] [B.IsClosedUnderIsomorphisms]
  [A.IsVerdierLeftLocalizing B] (L : C ⥤ D) [L.IsLocalization B.trW] {A' : ObjectProperty D}

/-- **A Verdier localization restricts to a localizing subcategory.**  If `L` is the Verdier
localization at `B`, `A` is left `B`-localizing and `L` maps `A` to `A'`, every object of `A'` being
isomorphic to the image of an object of `A`, then the functor `A ⥤ A'` induced by `L` is the Verdier
localization at the objects of `A` which lie in `B`. -/
theorem isLocalization_lift_ι_comp (h : ∀ X : A.FullSubcategory, A' ((A.ι ⋙ L).obj X))
    (h' : ∀ Y, A' Y → ∃ X, A X ∧ Nonempty (L.obj X ≅ Y)) :
    (A'.lift (A.ι ⋙ L) h).IsLocalization (B.inverseImage A.ι).trW := by
  let W := (B.inverseImage A.ι).trW
  have hW : W.IsInvertedBy (A'.lift (A.ι ⋙ L) h) := fun X Y f hf ↦ by
    have : IsIso (A'.ι.map ((A'.lift (A.ι ⋙ L) h).map f)) := Localization.inverts L B.trW _
      (trW_monotone inf_le_right _ ((A.trW_inverseImage_ι_iff B f).1 hf))
    exact isIso_of_reflects_iso (F := A'.ι) _
  let F := Localization.lift (A'.lift (A.ι ⋙ L) h) hW W.Q
  let e : W.Q ⋙ F ≅ A'.lift (A.ι ⋙ L) h := Localization.fac _ hW W.Q
  have hF : (F ⋙ A'.ι).FullyFaithful := IsVerdierLeftLocalizing.fullyFaithful A B (L₂ := L)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e A'.ι ≪≫ A'.liftCompιIso _ _)
  have := hF.full
  have := hF.faithful
  have : F.Faithful := Functor.Faithful.of_comp F A'.ι
  have : F.Full := Functor.Full.of_comp_faithful F A'.ι
  have : F.EssSurj := ⟨fun Y ↦ by
    obtain ⟨X, hX, ⟨i⟩⟩ := h' Y.obj Y.property
    exact ⟨W.Q.obj ⟨X, hX⟩, ⟨e.app ⟨X, hX⟩ ≪≫ A'.isoMk i⟩⟩⟩
  have : F.IsEquivalence := { }
  exact Functor.IsLocalization.of_equivalence_target W.Q W _ F.asEquivalence e

end CategoryTheory.ObjectProperty
