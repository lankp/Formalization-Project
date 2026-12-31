/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TwoTermComplex/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Right Kan extensions and colimits of sequences of modules

Two criteria for a functor to be a right Kan extension, and the exactness of colimits of sequences
of modules.

## Main results

* `CategoryTheory.Functor.isRightKanExtension_iff_of_fullyFaithful_whiskeringLeft`: the criterion
  by restriction along a functor `q` such that restriction along `q` is fully faithful.
* `CategoryTheory.Functor.isRightKanExtension_iff_of_iso_of_iso`: invariance under isomorphism.
* `ModuleCat.hasExactColimitsOfShape_nat`: colimits of sequences of modules are exact.
-/

@[expose] public section

open CategoryTheory Limits

universe w

namespace CategoryTheory.Functor

/-- Let `q : C' ⥤ C` be a functor such that restriction along `q` is fully faithful on functors to
`H`. A natural transformation `α : L ⋙ LF ⟶ F` makes `LF` a right Kan extension of `F` along `L` if
and only if its restriction makes `LF` one of `q ⋙ F` along `q ⋙ L`. -/
theorem isRightKanExtension_iff_of_fullyFaithful_whiskeringLeft
    {C C' D H : Type*} [Category* C] [Category* C']
    [Category* D] [Category* H] (q : C' ⥤ C)
    [((whiskeringLeft C' C H).obj q).Full]
    [((whiskeringLeft C' C H).obj q).Faithful]
    {L : C ⥤ D} {F : C ⥤ H} (LF : D ⥤ H) (α : L ⋙ LF ⟶ F) :
    LF.IsRightKanExtension α ↔ LF.IsRightKanExtension
      ((Functor.associator _ _ _).hom ≫ whiskerLeft q α) := by
  have : (RightExtension.precomp L F q).IsEquivalence := by
    apply CostructuredArrow.isEquivalenceMap₂
  let eq : (RightExtension.mk LF α).IsUniversal ≃
      (RightExtension.mk LF ((Functor.associator _ _ _).hom ≫ whiskerLeft q α)).IsUniversal :=
    (IsTerminal.isTerminalIffObj (RightExtension.precomp L F q)
      (RightExtension.mk LF α)).trans
      (IsTerminal.equivOfIso (CostructuredArrow.isoMk (Iso.refl _)))
  exact ⟨fun _ ↦ ⟨⟨eq (isUniversalOfIsRightKanExtension LF α)⟩⟩,
    fun _ ↦ ⟨⟨eq.symm (isUniversalOfIsRightKanExtension LF _)⟩⟩⟩

/-- Being a right Kan extension of `F` along `L` depends only on `F` and `L` up to isomorphism. -/
theorem isRightKanExtension_iff_of_iso_of_iso
    {C D H : Type*} [Category* C] [Category* D] [Category* H]
    {L₀ L₁ : C ⥤ D} {F₀ F₁ : C ⥤ H} (LF : D ⥤ H)
    (eL : L₀ ≅ L₁) (eF : F₁ ≅ F₀) (α : L₁ ⋙ LF ⟶ F₁) :
    LF.IsRightKanExtension α ↔
      LF.IsRightKanExtension (whiskerRight eL.hom LF ≫ α ≫ eF.hom) := by
  have h₁ := isRightKanExtension_iff_postcomp₁ (𝟭 D)
    (Functor.rightUnitor L₀ ≪≫ eL) α
  have heq : (Functor.associator L₀ (𝟭 D) LF).inv ≫
      whiskerRight (Functor.rightUnitor L₀ ≪≫ eL).hom LF ≫ α =
      whiskerRight eL.hom LF ≫ α := by ext; simp
  rw [heq] at h₁
  exact h₁.trans (isRightKanExtension_iff_of_iso₂
    (whiskerRight eL.hom LF ≫ α) (whiskerRight eL.hom LF ≫ α ≫ eF.hom)
    eF (Iso.refl LF) (by simp))

end CategoryTheory.Functor

namespace ModuleCat

/-- Colimits of sequences of `R`-modules are exact, for modules in any universe. -/
theorem hasExactColimitsOfShape_nat {R : Type*} [Ring R] :
    HasExactColimitsOfShape ℕ (ModuleCat.{w} R) := by
  let : AB5OfSize.{0, 0, w, w + 1} AddCommGrpCat.{w} :=
    AB5OfSize_of_univLE.{0, 0, w, w} AddCommGrpCat.{w}
  exact HasExactColimitsOfShape.domain_of_functor ℕ
    (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})

end ModuleCat
