/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/MorphismProperty/BaseChangeCommSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Base change of a morphism property across a commutative square
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.MorphismProperty

/-- Let `P` be a morphism property stable under base change and `a ≫ g = b ≫ h` a commutative square
whose composites end in `Y`. If the base change of `f : X ⟶ Y` along `g` has `P`, so does the base
change along `b` of its base change along `h`. -/
theorem pullbackSnd_of_comm {C : Type*} [Category* C] [HasPullbacks C]
    (P : MorphismProperty C) [P.IsStableUnderBaseChange] {X Y A A' D : C}
    (f : X ⟶ Y) (g : A ⟶ Y) (h : A' ⟶ Y) (a : D ⟶ A) (b : D ⟶ A')
    (comm : a ≫ g = b ≫ h) (hf : P (pullback.snd f g)) :
    P (pullback.snd (pullback.snd f h) b) := by
  have h₁ : P (pullback.snd (pullback.snd f g) a) :=
    IsStableUnderBaseChange.of_isPullback
      (P := P) (IsPullback.of_hasPullback (pullback.snd f g) a) hf
  let e₁ := pullbackLeftPullbackSndIso f g a
  have h₂ : P (pullback.snd f (a ≫ g)) := by
    apply (P.cancel_left_of_respectsIso e₁.hom _).mp
    simpa only [e₁, pullbackLeftPullbackSndIso_hom_snd] using h₁
  have h₃ : P (pullback.snd f (b ≫ h)) :=
    (congrArg (fun k ↦ P (pullback.snd f k)) comm).mp h₂
  let e₂ := pullbackLeftPullbackSndIso f h b
  apply (P.cancel_left_of_respectsIso e₂.hom _).mpr at h₃
  simpa only [e₂, pullbackLeftPullbackSndIso_hom_snd] using h₃

end CategoryTheory.MorphismProperty
