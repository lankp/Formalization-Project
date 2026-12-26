/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.CategoryTheory.Localization.BifunctorCommShiftTwoLiftingIso
public import StacksFrontier.CategoryTheory.Shift.DetectingCommShiftResolution

/-!
# Natural transformations restricting to a lifting isomorphism commute with the shifts

Let `G' : D₁ ⥤ D₂ ⥤ E` be induced from `ι ⋙ G`, for `G : C₁ ⥤ C₂ ⥤ E` and `ι : C₁' ⥤ C₁`, through
localization functors `ι ⋙ L₁ : C₁' ⥤ D₁` and `L₂ : C₂ ⥤ D₂`
(`CategoryTheory.Localization.Lifting₂`), with the commutation with the shifts descended from
that of `G`, and let every object of `C₁` be resolved by an object of `C₁'`, through a morphism
that `L₁` inverts.  A natural transformation `L₁ ⋙ G' ⋙ (- ∘ L₂) ⟶ G` that restricts on `C₁'`
to the lifting isomorphism then commutes with the shifts in both variables: on `C₁'` this is
`CategoryTheory.Localization.lifting₂_iso_hom_app_commShift`, and it extends along the
resolutions.  This is how the canonical map from the derived tensor product to
the total tensor complex, defined through K-flat resolutions of the first factor, is shown to
commute with the shifts.

## Main results

* `CategoryTheory.Localization.commShift₂Int_of_lifting₂`: **a natural transformation that
  restricts to the lifting isomorphism commutes with the shifts in both variables.**

## References

* [Stacks Project, Tag 0FPH](https://stacks.math.columbia.edu/tag/0FPH)
-/

@[expose] public noncomputable section

namespace CategoryTheory

open Category CategoryTheory.Functor CategoryTheory.Localization

variable {C₁ C₂ D₁ D₂ E : Type*} [Category* C₁] [Category* C₂]
  [Category* D₁] [Category* D₂] [Category* E]

namespace Localization

section Resolution

variable [Preadditive E] [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift D₁ ℤ] [HasShift D₂ ℤ]
  [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive]
  {C₁' : Type*} [Category* C₁'] [HasShift C₁' ℤ]
  (ι : C₁' ⥤ C₁) [ι.CommShift ℤ] (L₁ : C₁ ⥤ D₁) [L₁.CommShift ℤ]
  (L₂ : C₂ ⥤ D₂) [L₂.CommShift ℤ]
  (W₁ : MorphismProperty C₁') (W₂ : MorphismProperty C₂)
  [(ι ⋙ L₁).IsLocalization W₁] [L₂.IsLocalization W₂]
  [W₁.ContainsIdentities] [W₂.ContainsIdentities]
  (G : C₁ ⥤ C₂ ⥤ E) [G.CommShift₂Int] (G' : D₁ ⥤ D₂ ⥤ E)
  [Lifting₂ (ι ⋙ L₁) L₂ W₁ W₂ (ι ⋙ G) G']

/-- **A natural transformation out of a bifunctor induced through two localizations commutes with
the shifts in both variables as soon as it restricts to the lifting isomorphism**: let `G'` be
induced from `ι ⋙ G` through the localizations `ι ⋙ L₁` and `L₂`, with the descended commutation
`CategoryTheory.Functor.CommShift₂.ofLocalizationInt`, and let every object of `C₁` receive a
morphism from an object of `C₁'` inverted by `L₁`.  Then a natural transformation
`τ : L₁ ⋙ G' ⋙ (- ∘ L₂) ⟶ G` whose components at the objects of `C₁'` are those of the lifting
isomorphism commutes with the shifts in both variables.

This is the shape of the canonical map `K ⊗^L L ⟶ Tot(K ⊗ L)` of [Stacks, Tag 0FPH], with `C₁'`
the K-flat complexes. -/
theorem commShift₂Int_of_lifting₂
    (τ : L₁ ⋙ G' ⋙ (whiskeringLeft C₂ D₂ E).obj L₂ ⟶ G)
    (hτ : ∀ (X₁' : C₁') (X₂ : C₂), (τ.app (ι.obj X₁')).app X₂ =
      ((Lifting₂.iso (ι ⋙ L₁) L₂ W₁ W₂ (ι ⋙ G) G').hom.app X₁').app X₂)
    (hres : ∀ X₁ : C₁, ∃ (X₁' : C₁') (p : ι.obj X₁' ⟶ X₁), IsIso (L₁.map p)) :
    letI := Functor.CommShift₂.ofLocalizationInt (ι ⋙ L₁) L₂ W₁ W₂ (ι ⋙ G) G'
    NatTrans.CommShift₂Int τ := by
  let := Functor.CommShift₂.ofLocalizationInt (ι ⋙ L₁) L₂ W₁ W₂ (ι ⋙ G) G'
  refine { commShift_app := fun X₁ ↦ ?_, commShift_flipApp := fun X₂ ↦ ?_ }
  · obtain ⟨X₁', p, hp⟩ := hres X₁
    have h₁ : NatTrans.CommShift (τ.app (ι.obj X₁')) ℤ := by
      have e : τ.app (ι.obj X₁') =
          (Lifting₂.iso (ι ⋙ L₁) L₂ W₁ W₂ (ι ⋙ G) G').hom.app X₁' := by
        ext X₂
        exact hτ X₁' X₂
      rw [e]
      exact lifting₂_iso_hom_app_commShift (M := ℤ) (ι ⋙ L₁) L₂ W₁ W₂ (ι ⋙ G) G' X₁'
    have : IsIso ((L₁ ⋙ G' ⋙ (whiskeringLeft C₂ D₂ E).obj L₂).map p) := by
      dsimp
      infer_instance
    have e : τ.app X₁ = inv ((L₁ ⋙ G' ⋙ (whiskeringLeft C₂ D₂ E).obj L₂).map p) ≫
        τ.app (ι.obj X₁') ≫ G.map p := by
      rw [← τ.naturality, IsIso.inv_hom_id_assoc]
    rw [e, ← asIso_inv]
    have : NatTrans.CommShift
        (asIso ((L₁ ⋙ G' ⋙ (whiskeringLeft C₂ D₂ E).obj L₂).map p)).hom ℤ := by
      dsimp
      infer_instance
    infer_instance
  · refine NatTrans.commShift_of_whiskerLeft_of_resolution ι _ (fun a X₁ ↦ ?_) ?_
    · obtain ⟨X₁', p, hp⟩ := hres X₁
      have : IsIso (((L₁ ⋙ G' ⋙ (whiskeringLeft C₂ D₂ E).obj L₂).flip.obj X₂).map p) := by
        dsimp
        infer_instance
      exact ⟨X₁', p, NatTrans.isIso_map_shiftFunctor_map p a⟩
    · have := lifting₂_iso_hom_app_commShift (M := ℤ) L₂ (ι ⋙ L₁) W₂ W₁ (ι ⋙ G).flip G'.flip X₂
      have e : Functor.whiskerLeft ι (τ.flipApp X₂) =
          (Functor.associator ι L₁ (G'.flip.obj (L₂.obj X₂))).inv ≫
            ((Lifting₂.iso L₂ (ι ⋙ L₁) W₂ W₁ (ι ⋙ G).flip G'.flip).hom.app X₂ :
              (ι ⋙ L₁) ⋙ G'.flip.obj (L₂.obj X₂) ⟶ (ι ⋙ G).flip.obj X₂) := by
        ext X₁'
        exact (hτ X₁' X₂).trans (Category.id_comp _).symm
      rw [e]
      infer_instance

end Resolution

end Localization

end CategoryTheory

end
