/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/GlobalPresentationComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.ModulesOnSites.Sheaf.ExtensionByZeroUnitULift
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation

/-!
# Global presentations and Mathlib's presentations of sheaves of modules

`SheafOfModules.HasGlobalPresentation` presents the lift of a sheaf of modules to a universe that
contains the site. Mathlib's `SheafOfModules.Presentation` presents the sheaf itself.

## Main results

* `DCAG.SheafOfModules.hasGlobalPresentation_of_presentation`: the second gives the first.
* `DCAG.SheafOfModules.nonempty_presentation_of_hasGlobalPresentation`: the first gives the second,
  on an essentially small site.
* `DCAG.SheafOfModules.preservesFiniteLimits_moduleULift`: the lift of sheaves of modules to a
  larger universe preserves finite limits.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v r

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- The global sections of a sheaf of modules on an essentially small site are small. -/
theorem small_sections [EssentiallySmall.{r} C] (N : _root_.SheafOfModules.{r} R) :
    Small.{r} N.sections := by
  have : EssentiallySmall.{r} Cᵒᵖ := inferInstance
  have : HasLimitsOfShape Cᵒᵖ (Type r) := hasLimitsOfShape_of_essentiallySmall.{r} Cᵒᵖ (Type r)
  exact (Types.hasLimit_iff_small_sections
    (N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{r})).mp inferInstance

/-- The lift of abelian groups to a larger universe commutes with sheafification. -/
theorem preservesSheafification_uliftFunctor (J : GrothendieckTopology C)
    [J.WEqualsLocallyBijective AddCommGrpCat.{r}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v r}] :
    J.PreservesSheafification AddCommGrpCat.uliftFunctor.{max u v r, r} := by
  refine ⟨fun P Q φ hφ => ?_⟩
  change J.W (Functor.whiskerRight φ AddCommGrpCat.uliftFunctor.{max u v r, r})
  rw [J.W_iff_isLocallyBijective] at hφ ⊢
  obtain ⟨hι, hσ⟩ := hφ
  refine ⟨⟨fun {U} x y h => ?_⟩, ⟨fun {U} x => ?_⟩⟩
  · have h' := Presheaf.equalizerSieve_mem J φ x.down y.down (congrArg ULift.down h)
    convert h' using 1
    ext V f
    exact ULift.up_injective.eq_iff
  · have h' := Presheaf.imageSieve_mem J φ x.down
    convert h' using 1
    ext V f
    change (∃ t : ULift.{max u v r} (P.obj _),
      ULift.up (φ.app _ t.down) = ULift.up (Q.map f.op x.down)) ↔ _
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.down, congrArg ULift.down ht⟩,
      fun ⟨t, ht⟩ ↦ ⟨⟨t⟩, congrArg ULift.up ht⟩⟩

/-- The lift of sheaves of modules to a larger universe preserves finite limits. -/
theorem preservesFiniteLimits_moduleULift :
    PreservesFiniteLimits (moduleULift.{max u v r, r} R) := by
  let G := _root_.SheafOfModules.forget.{max u v r} R ⋙ PresheafOfModules.toPresheaf R.obj
  have hG : PreservesFiniteLimits (moduleULift.{max u v r, r} R ⋙ G) := by
    change PreservesFiniteLimits
      ((_root_.SheafOfModules.forget.{r} R ⋙ PresheafOfModules.toPresheaf R.obj) ⋙
        (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{r} AddCommGrpCat.{max u v r}).obj
          AddCommGrpCat.uliftFunctor.{max u v r, r})
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves (moduleULift.{max u v r, r} R) G

variable [HasWeakSheafify J AddCommGrpCat.{r}] [J.WEqualsLocallyBijective AddCommGrpCat.{r}]
  {N : _root_.SheafOfModules.{r} R}

/-- A sheaf of modules with a `SheafOfModules.Presentation` has a global presentation. -/
theorem hasGlobalPresentation_of_presentation (P : N.Presentation) : N.HasGlobalPresentation :=
  have : HasSheafify J AddCommGrpCat.{r} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  P.hasGlobalPresentation

/-- A sheaf of modules with a global presentation has a `SheafOfModules.Presentation`, on an
essentially small site. -/
theorem nonempty_presentation_of_hasGlobalPresentation [EssentiallySmall.{r} C]
    (h : N.HasGlobalPresentation) : Nonempty N.Presentation :=
  have : HasSheafify J AddCommGrpCat.{r} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have (N : _root_.SheafOfModules.{r} R) : Small.{r} N.sections := small_sections N
  h.nonempty_presentation_of_small_sections

end DCAG.SheafOfModules

end
