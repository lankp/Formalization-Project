/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Localization/BifunctorCommShiftTwoLiftingIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Localization.BifunctorCommShiftTwo
import Preliminaries.Tags.StacksAttribute

/-!
# The lifting isomorphism of a bifunctor on localizations

Let `G' : D₁ ⥤ D₂ ⥤ E` lift a bifunctor `G : C₁ ⥤ C₂ ⥤ E` through localizations `L₁` and `L₂`, and
let `G` commute with the shifts. For the structure
`CategoryTheory.Functor.CommShift₂.ofLocalization` on `G'`, the isomorphism of the lifting commutes
with the shifts. -/

@[expose] public noncomputable section

namespace CategoryTheory

open Category CategoryTheory.Functor

namespace Localization

section App

variable {C₁ C₂ D₁ D₂ E : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  [Category* E] {M : Type*} [AddMonoid M] [HasShift C₂ M] [HasShift D₂ M] [HasShift E M]
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
  [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
  [W₁.ContainsIdentities] [W₂.ContainsIdentities] [L₂.CommShift M]
  (G : C₁ ⥤ C₂ ⥤ E) (G' : D₁ ⥤ D₂ ⥤ E) [Lifting₂ L₁ L₂ W₁ W₂ G G']
  [∀ X₁ : C₁, (G.obj X₁).CommShift M]
  [∀ (X₁ Y₁ : C₁) (f : X₁ ⟶ Y₁), NatTrans.CommShift (G.map f) M]

/-- The component of the lifting isomorphism at an object of `C₁` commutes with the shift in the
second variable. -/
theorem lifting₂_iso_hom_app_commShift (X₁ : C₁) :
    letI := objCommShift (M := M) L₁ L₂ W₁ W₂ G G' (L₁.obj X₁)
    NatTrans.CommShift (F₁ := L₂ ⋙ G'.obj (L₁.obj X₁)) (F₂ := G.obj X₁)
      ((Lifting₂.iso L₁ L₂ W₁ W₂ G G').hom.app X₁) M := by
  let := objCommShift (M := M) L₁ L₂ W₁ W₂ G G' (L₁.obj X₁)
  constructor
  intro a
  ext X₂
  have hco := Functor.commShiftIso_comp_hom_app L₂ (G'.obj (L₁.obj X₁)) a X₂
  have hap := objCommShift_commShiftIso_hom_app_app L₁ L₂ W₁ W₂ G G' X₁ X₂ a
  -- the two components of the lifting isomorphism cancel, at the nesting the goal presents
  have key : ∀ Y : C₂, ((Lifting₂.iso L₁ L₂ W₁ W₂ G G').inv.app X₁).app Y ≫
      ((Lifting₂.iso L₁ L₂ W₁ W₂ G G').hom.app X₁).app Y = 𝟙 _ := fun Y ↦ by
    simp
  dsimp at hco hap ⊢
  rw [hco, hap]
  simp only [Category.assoc, ← Functor.map_comp, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app, Functor.map_id, Category.comp_id, Category.id_comp,
    Functor.comp_obj, key]

end App

section CommShiftTwo

variable {C₁ C₂ D₁ D₂ E : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  [Category* E] {M : Type*} [AddCommMonoid M] [HasShift C₁ M] [HasShift C₂ M] [HasShift D₁ M]
  [HasShift D₂ M] [HasShift E M]
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
  [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
  [W₁.ContainsIdentities] [W₂.ContainsIdentities] [L₁.CommShift M] [L₂.CommShift M]
  (G : C₁ ⥤ C₂ ⥤ E) (G' : D₁ ⥤ D₂ ⥤ E) [Lifting₂ L₁ L₂ W₁ W₂ G G']
  (h : CommShift₂Setup E M) [G.CommShift₂ h]

/-- The lifting isomorphism commutes with the shifts in both variables. -/
theorem lifting₂_iso_hom_commShift₂ :
    letI := Functor.CommShift₂.ofLocalization L₁ L₂ W₁ W₂ G G' h
    letI : ((((whiskeringLeft₂ E).obj L₁).obj L₂).obj G').CommShift₂ h :=
      inferInstanceAs ((L₁ ⋙ (G' ⋙ (whiskeringLeft C₂ D₂ E).obj L₂)).CommShift₂ h)
    NatTrans.CommShift₂ (Lifting₂.iso L₁ L₂ W₁ W₂ G G').hom h :=
  let := Functor.CommShift₂.ofLocalization L₁ L₂ W₁ W₂ G G' h
  let : ((((whiskeringLeft₂ E).obj L₁).obj L₂).obj G').CommShift₂ h :=
    inferInstanceAs ((L₁ ⋙ (G' ⋙ (whiskeringLeft C₂ D₂ E).obj L₂)).CommShift₂ h)
  { commShift_app X₁ := lifting₂_iso_hom_app_commShift L₁ L₂ W₁ W₂ G G' X₁
    commShift_flipApp X₂ :=
      lifting₂_iso_hom_app_commShift L₂ L₁ W₂ W₁ G.flip G'.flip X₂ }

end CommShiftTwo

section Int

variable {C₁ C₂ D₁ D₂ E : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  [Category* E] [Preadditive E] [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift D₁ ℤ] [HasShift D₂ ℤ]
  [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive]
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
  [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
  [W₁.ContainsIdentities] [W₂.ContainsIdentities] [L₁.CommShift ℤ] [L₂.CommShift ℤ]
  (G : C₁ ⥤ C₂ ⥤ E) (G' : D₁ ⥤ D₂ ⥤ E) [Lifting₂ L₁ L₂ W₁ W₂ G G'] [G.CommShift₂Int]

/-- The lifting isomorphism commutes with the shifts by `ℤ` in both variables, with the sign
`(-1) ^ (p * q)`. -/
theorem lifting₂_iso_hom_commShift₂Int :
    letI := Functor.CommShift₂.ofLocalizationInt L₁ L₂ W₁ W₂ G G'
    letI : ((((whiskeringLeft₂ E).obj L₁).obj L₂).obj G').CommShift₂Int :=
      inferInstanceAs ((L₁ ⋙ (G' ⋙ (whiskeringLeft C₂ D₂ E).obj L₂)).CommShift₂Int)
    NatTrans.CommShift₂Int (Lifting₂.iso L₁ L₂ W₁ W₂ G G').hom :=
  lifting₂_iso_hom_commShift₂ L₁ L₂ W₁ W₂ G G' CommShift₂Setup.int

end Int

end Localization

end CategoryTheory

end
