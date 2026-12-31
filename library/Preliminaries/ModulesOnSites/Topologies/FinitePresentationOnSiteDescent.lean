/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FinitePresentationOnSiteDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation

/-!
# Finite presentation on a site and Mathlib's finite presentation

`SheafOfModules.HasFiniteGlobalPresentation` presents the lift of a sheaf of modules to a larger
universe. Mathlib's `SheafOfModules.Presentation` presents the sheaf itself.

## Main results

* `DCAG.SheafOfModules.exists_isFinite_presentation_of_hasFiniteGlobalPresentation_of_small`: the
  first gives a finite presentation of the second kind, if the global sections of sheaves of modules
  are small.
* `DCAG.SheafOfModules.isFinitePresentation_of_isFinitePresentationOnSite_of_small`: a sheaf of
  modules of finite presentation on the site is of finite presentation in Mathlib's sense.

## References

* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SheafOfModules

universe r v u

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}
  [HasSheafify J AddCommGrpCat.{r}] [J.WEqualsLocallyBijective AddCommGrpCat.{r}]

/-- A sheaf of modules with a finite global presentation has a finite `SheafOfModules.Presentation`,
if the global sections of sheaves of modules are small. -/
theorem exists_isFinite_presentation_of_hasFiniteGlobalPresentation_of_small
    [∀ N : _root_.SheafOfModules.{r} R, Small.{r} N.sections]
    {M : _root_.SheafOfModules.{r} R} (h : M.HasFiniteGlobalPresentation) :
    ∃ P : M.Presentation, P.IsFinite := by
  obtain ⟨n, k, P, Q, ι, κ, ⟨hP⟩, ⟨hQ⟩, a, b, hab, ⟨hb⟩⟩ := h
  obtain ⟨p, f, g, hf, hg⟩ := exists_presentation_of_small_sections hP hQ hb
  exact ⟨p, ⟨⟨Finite.of_surjective f hf⟩, ⟨Finite.of_surjective g hg⟩⟩⟩

omit [HasSheafify J AddCommGrpCat.{r}] [J.WEqualsLocallyBijective AddCommGrpCat.{r}] in
/-- A sheaf of modules of finite presentation on the site is of finite presentation in Mathlib's
sense, if the global sections of sheaves of modules are small. -/
theorem isFinitePresentation_of_isFinitePresentationOnSite_of_small
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{r}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{r}]
    [∀ (X : C) (N : _root_.SheafOfModules.{r} (R.over X)), Small.{r} N.sections]
    (M : _root_.SheafOfModules.{r} R) [M.IsFinitePresentationOnSite] :
    M.IsFinitePresentation := by
  rw [DCAG.SheafOfModules.isFinitePresentation_iff_exists_cover_finite_presentations]
  refine ⟨{ X : C // (M.over X).HasFiniteGlobalPresentation }, Subtype.val, ?_, ?_⟩
  · intro X
    obtain ⟨I, V, f, hf, hV⟩ :=
      _root_.SheafOfModules.IsFinitePresentationOnSite.locally_hasFiniteGlobalPresentation
        (F := M) X
    refine J.superset_covering ?_ hf
    refine (Sieve.generate_le_iff _ _).mpr ?_
    intro W g hg
    obtain ⟨i⟩ := hg
    exact ⟨⟨V i, hV i⟩, ⟨𝟙 _⟩⟩
  · intro i
    exact exists_isFinite_presentation_of_hasFiniteGlobalPresentation_of_small i.property

end DCAG.SheafOfModules

end
