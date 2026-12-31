/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/PrecompQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-!
# Left derived functors along a localization that factors through a quotient

Let `q : C' ⥤ C` be a functor such that precomposition with `q` is fully faithful on natural
transformations of functors to `H`, and let `L : C ⥤ D` be a functor.

## Main results

* `CategoryTheory.Functor.isRightKanExtension_precomp_whiskering`: a right Kan extension along `L`
  is one along `q ⋙ L`.
* `CategoryTheory.Functor.isLeftDerivedFunctor_precomp_whiskering`: the same for left derived
  functors.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} {C' : Type u₂} {D : Type u₃} {H : Type u₄}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} D] [Category.{v₄} H]

/-- If precomposition with `q` is fully faithful on natural transformations of functors to `H`, then
a right Kan extension along `L` with values in `H` is one along `q ⋙ L`. -/
theorem isRightKanExtension_precomp_whiskering (q : C' ⥤ C)
    [((whiskeringLeft C' C H).obj q).Full] [((whiskeringLeft C' C H).obj q).Faithful]
    {L : C ⥤ D} {F : C ⥤ H} (LF : D ⥤ H) (α : L ⋙ LF ⟶ F) [LF.IsRightKanExtension α] :
    LF.IsRightKanExtension ((associator q L LF).hom ≫ whiskerLeft q α) := by
  have : (RightExtension.precomp L F q).IsEquivalence := by
    apply CostructuredArrow.isEquivalenceMap₂
  let e : (RightExtension.mk LF α).IsUniversal ≃
      (RightExtension.mk LF ((associator q L LF).hom ≫ whiskerLeft q α)).IsUniversal :=
    (IsTerminal.isTerminalIffObj (RightExtension.precomp L F q)
      (RightExtension.mk LF α)).trans
      (IsTerminal.equivOfIso (CostructuredArrow.isoMk (Iso.refl _)))
  exact ⟨⟨e (isUniversalOfIsRightKanExtension LF α)⟩⟩

/-- If precomposition with `q` is fully faithful on natural transformations of functors to `H`, then
a left derived functor along `L` with values in `H` is one along `q ⋙ L`, for every class `W'` at
which `q ⋙ L` is a localization. -/
theorem isLeftDerivedFunctor_precomp_whiskering (q : C' ⥤ C)
    [((whiskeringLeft C' C H).obj q).Full] [((whiskeringLeft C' C H).obj q).Faithful]
    {L : C ⥤ D} {F : C ⥤ H} (LF : D ⥤ H) (α : L ⋙ LF ⟶ F)
    (W : MorphismProperty C) [L.IsLocalization W] [LF.IsLeftDerivedFunctor α W]
    (W' : MorphismProperty C') [(q ⋙ L).IsLocalization W'] :
    LF.IsLeftDerivedFunctor ((associator q L LF).hom ≫ whiskerLeft q α) W' := by
  have := IsLeftDerivedFunctor.isRightKanExtension LF α W
  rw [isLeftDerivedFunctor_iff_isRightKanExtension]
  exact isRightKanExtension_precomp_whiskering q LF α

end CategoryTheory.Functor

end
