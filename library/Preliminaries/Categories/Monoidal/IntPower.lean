/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/IntPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Cancelling and regrouping tensor factors
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u

namespace DCAG.IntPower

section

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- If `A ⊗ B ≅ 𝟙_ D`, then whiskering on the right by `A` is injective on morphisms. -/
theorem cancel_tensor_right {X Y A B : D} (e : A ⊗ B ≅ 𝟙_ D) (f g : X ⟶ Y)
    (h : f ▷ A = g ▷ A) : f = g := by
  have h' : (f ▷ A) ▷ B = (g ▷ A) ▷ B := congrArg (fun k ↦ k ▷ B) h
  have hh (k : X ⟶ Y) :
      (k ▷ A) ▷ B ≫ (α_ Y A B).hom ≫ Y ◁ e.hom ≫ (ρ_ Y).hom =
        (α_ X A B).hom ≫ X ◁ e.hom ≫ (ρ_ X).hom ≫ k := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  apply (cancel_epi ((α_ X A B).hom ≫ X ◁ e.hom ≫ (ρ_ X).hom)).mp
  simpa only [← hh, Category.assoc] using
    congrArg (fun k ↦ k ≫ (α_ Y A B).hom ≫ Y ◁ e.hom ≫ (ρ_ Y).hom) h'

variable [BraidedCategory D]

/-- Regrouping a tensor square of a pair: `(A ⊗ B) ⊗ (A ⊗ B) ≅ (A ⊗ A) ⊗ (B ⊗ B)`, by
braiding the inner `B ⊗ A`. -/
noncomputable def pairShuffle (A B : D) :
    (A ⊗ B) ⊗ (A ⊗ B) ≅ (A ⊗ A) ⊗ (B ⊗ B) :=
  (α_ A B (A ⊗ B)) ≪≫ whiskerLeftIso A (α_ B A B).symm ≪≫
    whiskerLeftIso A (whiskerRightIso (β_ B A) B) ≪≫
    whiskerLeftIso A (α_ A B B) ≪≫ (α_ A A (B ⊗ B)).symm

end

end DCAG.IntPower

end
