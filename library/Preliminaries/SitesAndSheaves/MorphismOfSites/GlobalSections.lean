/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/MorphismOfSites/GlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Final.Type
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs

/-!
# Global sections along a morphism of sites

Let `u : C ⥤ D` be a morphism of sites and `F` a sheaf of sets on `D`. Restriction along `u` is a
bijection between the global sections of `F` and those of its restriction to `C`.

## Main results

* `CategoryTheory.Functor.bijective_sectionsPrecomp_of_isMorphismOfSites`: the bijection, in the
  universe of the morphism of sites.
* `CategoryTheory.Functor.bijective_sectionsPrecomp_of_isMorphismOfSites_ulift`: the bijection, in
  a smaller universe.

## References

* [Stacks Project, Tag 00X1](https://stacks.math.columbia.edu/tag/00X1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w t v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The global sections of a sheaf of sets are the morphisms from the final sheaf. -/
private def sectionsEquivHomTerminal (L : GrothendieckTopology C) (F : Sheaf L (Type w)) :
    F.obj.sections ≃ (Sheaf.terminal L Types.isTerminalPUnit ⟶ F) :=
  (F.obj.sectionsEquivHom PUnit).trans
    (Sheaf.homEquiv (X := Sheaf.terminal L Types.isTerminalPUnit) (Y := F)).symm

/-- If `a : C ⥤ D` is a morphism of sites and `F` a sheaf of sets on `D`, then restriction along `a`
is a bijection from the global sections of `F` to those of its restriction to `C`. -/
theorem bijective_sectionsPrecomp_of_isMorphismOfSites (a : C ⥤ D)
    [ha : IsMorphismOfSites.{w} a J K] (F : Sheaf K (Type w)) :
    Function.Bijective (Functor.sectionsPrecomp a.op (P := F.obj)) := by
  obtain ⟨L, ⟨adj⟩, hL⟩ := ha.hasExactLeftAdjoint
  let T := Sheaf.terminal J (Types.isTerminalPUnit.{w})
  let e : L.obj T ≅ Sheaf.terminal K Types.isTerminalPUnit :=
    (IsTerminal.isTerminalObj L T
      (Sheaf.isTerminalTerminal J Types.isTerminalPUnit)).uniqueUpToIso
      (Sheaf.isTerminalTerminal K Types.isTerminalPUnit)
  let E : F.obj.sections ≃ (a.op ⋙ F.obj).sections :=
    (sectionsEquivHomTerminal K F).trans
      ((Iso.homCongr e.symm (Iso.refl F)).trans
        ((adj.homEquiv T F).trans
          (sectionsEquivHomTerminal J ((a.sheafPushforwardContinuous (Type w) J K).obj F)).symm))
  have hE : ⇑E = Functor.sectionsPrecomp a.op := by
    funext s
    apply (sectionsEquivHomTerminal J ((a.sheafPushforwardContinuous (Type w) J K).obj F)).injective
    have ht : adj.homEquiv T _ e.hom = 𝟙 T :=
      (Sheaf.isTerminalTerminal J Types.isTerminalPUnit).hom_ext _ _
    simp only [E, Equiv.trans_apply]
    change adj.homEquiv T F (e.hom ≫ (sectionsEquivHomTerminal K F) s) = _
    rw [adj.homEquiv_naturality_right, ht]
    apply Sheaf.hom_ext
    ext V x
    rfl
  rw [← hE]
  exact E.bijective

/-- Restriction along a morphism of sites `a` is a bijection on the global sections of a sheaf of
sets in a universe `t`, if `a` is a morphism of sites for sheaves in the universe `max t w`. -/
theorem bijective_sectionsPrecomp_of_isMorphismOfSites_ulift (a : C ⥤ D)
    [IsMorphismOfSites.{max t w} a J K] (F : Sheaf K (Type t)) :
    Function.Bijective (Functor.sectionsPrecomp a.op (P := F.obj)) := by
  let F' := (sheafCompose K uliftFunctor.{w, t}).obj F
  let E := Types.sectionsEquiv.{w} F.obj
  let E' := Types.sectionsEquiv.{w} (a.op ⋙ F.obj)
  have he : Functor.sectionsPrecomp a.op (P := F.obj) =
      E'.symm ∘ Functor.sectionsPrecomp a.op (P := F'.obj) ∘ E := rfl
  rw [he]
  exact E'.symm.bijective.comp
    ((bijective_sectionsPrecomp_of_isMorphismOfSites.{max t w} (J := J) a F').comp E.bijective)

end CategoryTheory.Functor
