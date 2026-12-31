/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSpaceGlobalPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallEtaleAffineSectionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackChartInjectives
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison

/-!
# Global presentations on charts

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_etaleModulePullback_chartToSpace_iff`: the
  restriction of a module to the space of a chart is quasi-coherent if and only if that to the
  localization is.
* `AlgebraicGeometry.Space.hasGlobalPresentation_etaleModulePullback_chartToSpace`: if the
  restriction of a module to the localization at a chart has a global presentation, so has that to
  the space of the chart.
* `AlgebraicGeometry.Space.hasGlobalPresentation_over_of_isAffine`: the restriction of a
  quasi-coherent module to an affine chart has a global presentation.
* `AlgebraicGeometry.Space.nonempty_presentation_modulePullback_chartToSpace_of_isAffine`: the
  pullback of a quasi-coherent module to the space of an affine chart has a global presentation.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_of_coversTop_etaleModulePullback`: a module is
  quasi-coherent if its restrictions to the spaces of the charts of a covering are.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- The restriction of a module to the space of a chart is quasi-coherent if and only if that to the
localization is. -/
theorem isQuasicoherentOnSite_etaleModulePullback_chartToSpace_iff
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X)) (W : SmallEtale B S hS X.1) :
    ((etaleModulePullback B S hS (chartToSpace B S hS X W)
        (isEtale_chartToSpace B S hS X W)).obj M).IsQuasicoherentOnSite ↔
      (M.over W).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_chartSmallEtaleRestriction_iff B S hS X M W

/-- If the restriction of a module to the localization at a chart has a global presentation, so has
that to the space of the chart. -/
theorem hasGlobalPresentation_etaleModulePullback_chartToSpace
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X)) (W : SmallEtale B S hS X.1)
    (h : (M.over W).HasGlobalPresentation) :
    ((etaleModulePullback B S hS (chartToSpace B S hS X W)
      (isEtale_chartToSpace B S hS X W)).obj M).HasGlobalPresentation := by
  let E : SmallEtale B S hS (chartSpace B S hS X W).1 ≌ Over W :=
    SmallEtale.chartLocalizationEquivalence B S hS X.1 W
  have : E.functor.IsContinuous (SmallEtale.topology B S hS (chartSpace B S hS X W).1)
      ((SmallEtale.topology B S hS X.1).over W) :=
    isContinuous_chartLocalization_chartSpace B S hS X W
  have : E.inverse.IsContinuous ((SmallEtale.topology B S hS X.1).over W)
      (SmallEtale.topology B S hS (chartSpace B S hS X W).1) :=
    isContinuous_chartLocalizationInverse_chartSpace B S hS X W
  let φ : structureRingSheaf B S hS (chartSpace B S hS X W) ⟶
      DCAG.SheafOfModules.reindexRing (SmallEtale.topology B S hS (chartSpace B S hS X W).1) E
        ((structureRingSheaf B S hS X).over W) := 𝟙 _
  have e : (SheafOfModules.pushforward.{u} φ).obj (M.over W) ≅
      (etaleModulePullback B S hS (chartToSpace B S hS X W)
        (isEtale_chartToSpace B S hS X W)).obj M :=
    (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (fun _ _ _ ↦ by ext x; rfl))
  exact SheafOfModules.HasGlobalPresentation.of_iso e
    (DCAG.SheafOfModules.hasGlobalPresentation_reindex
      (J' := SmallEtale.topology B S hS (chartSpace B S hS X W).1) E _ _ h)

/-- The restriction of a quasi-coherent module to an affine chart has a global presentation. -/
theorem hasGlobalPresentation_over_of_isAffine (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) (W : (smallEtaleRingedSite B S hS X.1 X.2).C)
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj W))) :
    (M.over W).HasGlobalPresentation := by
  obtain ⟨_, _, g, hcov, hbc⟩ :=
    SmallEtale.exists_hasSectionBaseChangeOn_of_isQuasicoherentOnSite B S hS X.1 X.2 M hM W hW
  exact SmallEtale.hasGlobalPresentation_of_hasSectionBaseChangeOn B S hS X.1 X.2
    (M.over W) hW g hcov hbc

/-- The pullback of a quasi-coherent module to the space of an affine chart has a global
presentation. -/
theorem nonempty_presentation_modulePullback_chartToSpace_of_isAffine
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite)
    (W : SmallEtale B S hS X.1)
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj W))) :
    Nonempty ((modulePullback B S hS (chartToSpace B S hS X W)).obj M).Presentation := by
  have hws : HasWeakSheafify
      (smallEtaleRingedSite B S hS (chartSpace B S hS X W).1
        (chartSpace B S hS X W).2).J AddCommGrpCat.{u} := by
    change HasWeakSheafify (SmallEtale.topology B S hS (chartSpace B S hS X W).1)
      AddCommGrpCat.{u}
    infer_instance
  have hwl : (smallEtaleRingedSite B S hS (chartSpace B S hS X W).1
      (chartSpace B S hS X W).2).J.WEqualsLocallyBijective AddCommGrpCat.{u} := by
    change (SmallEtale.topology B S hS (chartSpace B S hS X W).1).WEqualsLocallyBijective
      AddCommGrpCat.{u}
    infer_instance
  have hes : EssentiallySmall.{u}
      (smallEtaleRingedSite B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2).C := by
    change EssentiallySmall.{u} (SmallEtale B S hS (chartSpace B S hS X W).1)
    infer_instance
  obtain ⟨P⟩ := DCAG.SheafOfModules.nonempty_presentation_of_hasGlobalPresentation
    (hasGlobalPresentation_etaleModulePullback_chartToSpace B S hS X M W
      (hasGlobalPresentation_over_of_isAffine B S hS X M hM W hW))
  exact ⟨SheafOfModules.Presentation.ofIsIso
    ((modulePullbackIsoEtaleModulePullback B S hS (chartToSpace B S hS X W)
      (isEtale_chartToSpace B S hS X W)).app M).inv P⟩

/-- A module is quasi-coherent if its restrictions to the spaces of the charts of a covering are. -/
theorem isQuasicoherentOnSite_of_coversTop_etaleModulePullback {I : Type (u + 1)}
    (W : I → SmallEtale B S hS X.1)
    (hcov : (SmallEtale.topology B S hS X.1).CoversTop W)
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (h : ∀ i, ((etaleModulePullback B S hS (chartToSpace B S hS X (W i))
      (isEtale_chartToSpace B S hS X (W i))).obj M).IsQuasicoherentOnSite) :
    M.IsQuasicoherentOnSite :=
  (DCAG.SheafOfModules.isQuasicoherentOnSite_iff_exists_cover_isQuasicoherentOnSite M).2
    ⟨I, W, hcov, fun i ↦
      (isQuasicoherentOnSite_etaleModulePullback_chartToSpace_iff B S hS X M (W i)).1 (h i)⟩

end AlgebraicGeometry.Space

end
