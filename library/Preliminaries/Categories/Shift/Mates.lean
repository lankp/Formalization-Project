/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Shift/Mates.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Mates and shifts

Let `L₁ ⊣ R₁` and `L₂ ⊣ R₂` be adjunctions that are compatible with shifts by `A`, and let `G` and
`H` be functors that commute with the shifts. The bijection between the transformations
`G ⋙ L₂ ⟶ L₁ ⋙ H` and `R₁ ⋙ G ⟶ H ⋙ R₂` preserves those that commute with the shifts, in both
directions.

## Main results

* `CategoryTheory.NatTrans.commShift_mateEquiv`: the mate of `G ⋙ L₂ ⟶ L₁ ⋙ H` commutes with the
  shifts
* `CategoryTheory.NatTrans.commShift_mateEquiv_symm`: the mate of `R₁ ⋙ G ⟶ H ⋙ R₂` commutes with
  the shifts -/

@[expose] public noncomputable section

namespace CategoryTheory

open Category CategoryTheory.Functor Adjunction

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type*} [AddMonoid A]
  {C : Type u₁} {D : Type u₂} {E : Type u₃} {F : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} F]
  [HasShift C A] [HasShift D A] [HasShift E A] [HasShift F A]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  [G.CommShift A] [H.CommShift A] [L₁.CommShift A] [R₁.CommShift A]
  [L₂.CommShift A] [R₂.CommShift A]
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) [adj₁.CommShift A] [adj₂.CommShift A]

namespace NatTrans

/-- If `R₁ ⋙ G ⟶ H ⋙ R₂` commutes with the shifts, then so does its mate `G ⋙ L₂ ⟶ L₁ ⋙ H`. -/
instance commShift_mateEquiv_symm (β : R₁ ⋙ G ⟶ H ⋙ R₂) [NatTrans.CommShift β A] :
    NatTrans.CommShift
      ((mateEquiv adj₁ adj₂).symm (TwoSquare.mk _ _ _ _ β)) A := by
  rw [mateEquiv_symm_apply]
  dsimp only [TwoSquare.mk]
  infer_instance

/-- The mate in the other direction of a shift-compatible 2-square is shift-compatible. -/
instance commShift_mateEquiv (α : G ⋙ L₂ ⟶ L₁ ⋙ H) [NatTrans.CommShift α A] :
    NatTrans.CommShift (mateEquiv adj₁ adj₂ (TwoSquare.mk _ _ _ _ α)) A := by
  rw [mateEquiv_apply]
  dsimp only [TwoSquare.mk]
  infer_instance

end NatTrans

end CategoryTheory

end
