/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import StacksFrontier.CategoryTheory.Shift.DetectingCommShift

/-!
# A transformation compatible with shift-compatible comparisons commutes with the shifts

Let `Q : C ⥤ D` be essentially surjective and compatible with the shifts, let `F₁`, `F₂` be
bifunctors on `D` and `G` a bifunctor on `C`, all commuting with the shifts in both variables, and
let `τᵢ : Q ⋙ Fᵢ ⋙ (- ∘ Q) ⟶ G` be natural transformations commuting with the shifts.  A natural
transformation `θ : F₁ ⟶ F₂` with `θ ≫ τ₂ = τ₁` commutes with the shifts as soon as `τ₂` is
invertible on enough objects.  This is the shape of the comparison of two derived tensor products
through their canonical maps to the total tensor complex (Stacks 0FPH).

## Main results

* `CategoryTheory.NatTrans.commShift₂Int_of_comp_eq`: the statement.

## References

* [Stacks Project, Tag 0FPH](https://stacks.math.columbia.edu/tag/0FPH)
-/

@[expose] public section

namespace CategoryTheory

open Category

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive E] [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor E n).Additive]
  (Q : C ⥤ D) [Q.EssSurj] [Q.CommShift ℤ]
  {F₁ F₂ : D ⥤ D ⥤ E} [F₁.CommShift₂Int] [F₂.CommShift₂Int]
  {G : C ⥤ C ⥤ E} [G.CommShift₂Int]

/-- **A natural transformation of bifunctors carrying one shift-compatible comparison to another
commutes with the shifts**: let `τ₁ : Q ⋙ F₁ ⋙ (- ∘ Q) ⟶ G` and `τ₂ : Q ⋙ F₂ ⋙ (- ∘ Q) ⟶ G`
commute with the shifts in both variables, and let `θ : F₁ ⟶ F₂` satisfy `θ ≫ τ₂ = τ₁` on the
image of `Q`.  If every object of `D` is the image of an object at which `τ₂` is invertible in
the other variable, in each variable, then `θ` commutes with the shifts in both variables.

This is how the identification of two derived tensor products compatible with their canonical
maps to the total tensor complex (Stacks 0FPH) is shown to commute with the shifts: the canonical
map is invertible on K-flat complexes, which resolve every complex. -/
theorem NatTrans.commShift₂Int_of_comp_eq (θ : F₁ ⟶ F₂)
    (τ₁ : Q ⋙ F₁ ⋙ (Functor.whiskeringLeft C D E).obj Q ⟶ G)
    (τ₂ : Q ⋙ F₂ ⋙ (Functor.whiskeringLeft C D E).obj Q ⟶ G)
    [NatTrans.CommShift₂Int τ₁] [NatTrans.CommShift₂Int τ₂]
    (hθ : ∀ K L : C, (θ.app (Q.obj K)).app (Q.obj L) ≫ (τ₂.app K).app L = (τ₁.app K).app L)
    (h₁ : ∀ Y₁ : D, ∃ (K : C) (_ : Q.obj K ≅ Y₁), IsIso (τ₂.app K))
    (h₂ : ∀ Y₂ : D, ∃ (L : C) (_ : Q.obj L ≅ Y₂), IsIso (τ₂.flipApp L)) :
    NatTrans.CommShift₂Int θ where
  commShift_app Y₁ := by
    obtain ⟨K, e, _⟩ := h₁ Y₁
    have hK : NatTrans.CommShift (θ.app (Q.obj K)) ℤ := by
      refine NatTrans.commShift_of_whiskerLeft Q _ ?_
      have e' : Functor.whiskerLeft Q (θ.app (Q.obj K)) = τ₁.app K ≫ inv (τ₂.app K) := by
        rw [IsIso.eq_comp_inv]
        ext L
        exact hθ K L
      have : NatTrans.CommShift (τ₁.app K) ℤ := NatTrans.CommShift₂.commShift_app K
      have : NatTrans.CommShift (asIso (τ₂.app K)).hom ℤ := NatTrans.CommShift₂.commShift_app K
      rw [e', ← asIso_inv]
      infer_instance
    have : θ.app Y₁ = F₁.map e.inv ≫ θ.app (Q.obj K) ≫ F₂.map e.hom := by
      rw [← θ.naturality, ← Category.assoc, ← F₁.map_comp, Iso.inv_hom_id, F₁.map_id,
        Category.id_comp]
    rw [this]
    infer_instance
  commShift_flipApp Y₂ := by
    obtain ⟨L, e, _⟩ := h₂ Y₂
    have hL : NatTrans.CommShift (θ.flipApp (Q.obj L)) ℤ := by
      refine NatTrans.commShift_of_whiskerLeft Q _ ?_
      have e' : Functor.whiskerLeft Q (θ.flipApp (Q.obj L)) =
          τ₁.flipApp L ≫ inv (τ₂.flipApp L) := by
        rw [IsIso.eq_comp_inv]
        ext K
        exact hθ K L
      have : NatTrans.CommShift (τ₁.flipApp L) ℤ := NatTrans.CommShift₂.commShift_flipApp L
      have : NatTrans.CommShift (asIso (τ₂.flipApp L)).hom ℤ :=
        NatTrans.CommShift₂.commShift_flipApp L
      rw [e', ← asIso_inv]
      infer_instance
    have : θ.flipApp Y₂ = F₁.flip.map e.inv ≫ θ.flipApp (Q.obj L) ≫ F₂.flip.map e.hom := by
      ext X
      dsimp
      rw [NatTrans.naturality_assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
        Category.comp_id]
    rw [this]
    infer_instance

end CategoryTheory

end
