/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartRestrictionQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalenceClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence

/-!
# Quasi-coherence on an étale chart

## Main definitions

* `AlgebraicGeometry.Space.chartStructureRingSheaf`: the structure sheaf on the small étale site of
  an étale chart of `X`, as a sheaf of rings.
* `AlgebraicGeometry.Space.chartSmallEtaleRestriction`: the restriction of an `𝒪_X`-module to an
  étale chart `U`, as a module on the small étale site of `U`.

## Main results

* `AlgebraicGeometry.Space.isCocontinuous_chartLocalizationEquivalence_functor`: the functor from
  the étale site of the chart to the localization is cocontinuous.
* `AlgebraicGeometry.Space.isCocontinuous_chartLocalizationEquivalence_inverse`: the inverse
  functor, from the localization to the étale site of the chart, is cocontinuous.
* `AlgebraicGeometry.Space.isDenseSubsite_chartLocalizationEquivalence_inverse`: the localization at
  a chart is a dense subsite of the étale site of the chart.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_chartSmallEtaleRestriction_iff`: the restriction of
  `M` to the small étale site of a chart is quasi-coherent if and only if that to the localization
  is.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_chartSmallEtaleRestriction`: the restriction of a
  quasi-coherent `𝒪_X`-module to the small étale site of a chart is quasi-coherent.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DM](https://stacks.math.columbia.edu/tag/03DM)
* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- The functor from the étale site of the chart to the localization is cocontinuous. -/
instance isCocontinuous_chartLocalizationEquivalence_functor (U : SmallEtale B S hS X.1) :
    (SmallEtale.chartLocalizationEquivalence B S hS X.1 U).functor.IsCocontinuous
      (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
      ((SmallEtale.topology B S hS X.1).over U) :=
  @Functor.IsDenseSubsite.instIsCocontinuous _ _ _ _ _ _ _
    (isDenseSubsite_chartLocalization_chartSpace B S hS X U)

/-- The inverse functor, from the localization to the étale site of the chart, is cocontinuous. -/
instance isCocontinuous_chartLocalizationEquivalence_inverse (U : SmallEtale B S hS X.1) :
    (SmallEtale.chartLocalizationEquivalence B S hS X.1 U).inverse.IsCocontinuous
      ((SmallEtale.topology B S hS X.1).over U)
      (SmallEtale.topology B S hS (chartSpace B S hS X U).1) :=
  (Adjunction.isCocontinuous_iff_coverPreserving
      ((SmallEtale.topology B S hS X.1).over U)
      (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
      (SmallEtale.chartLocalizationEquivalence B S hS X.1 U).symm.toAdjunction).2
    (@Functor.IsDenseSubsite.coverPreserving _ _ _ _ _ _ _
      (isDenseSubsite_chartLocalization_chartSpace B S hS X U))

/-- The localization at a chart is a dense subsite of the étale site of the chart. -/
instance isDenseSubsite_chartLocalizationEquivalence_inverse (U : SmallEtale B S hS X.1) :
    (SmallEtale.chartLocalizationEquivalence B S hS X.1 U).inverse.IsDenseSubsite
      ((SmallEtale.topology B S hS X.1).over U)
      (SmallEtale.topology B S hS (chartSpace B S hS X U).1) :=
  @Equivalence.isDenseSubsite_inverse_of_isCocontinuous _ _
    (SmallEtale.topology B S hS (chartSpace B S hS X U).1) _ _
    ((SmallEtale.topology B S hS X.1).over U)
    (SmallEtale.chartLocalizationEquivalence B S hS X.1 U)
    (isCocontinuous_chartLocalizationEquivalence_functor B S hS X U)
    (isCocontinuous_chartLocalizationEquivalence_inverse B S hS X U)

/-- The structure sheaf on the small étale site of an étale chart of `X`, as a sheaf of rings. -/
noncomputable abbrev chartStructureRingSheaf (U : SmallEtale B S hS X.1) :
    Sheaf (SmallEtale.topology B S hS (chartSpace B S hS X U).1) RingCat.{u} :=
  (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
    (chartSpace B S hS X U).1 (chartSpace B S hS X U).2).O)

/-- The restriction of an `𝒪_X`-module to an étale chart `U`, as a module on the small étale site of
`U`. -/
noncomputable def chartSmallEtaleRestriction
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X)) (U : SmallEtale B S hS X.1) :
    SheafOfModules.{u} (chartStructureRingSheaf B S hS X U) :=
  (@SheafOfModules.pushforward _ _ _ _
    (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
    ((SmallEtale.topology B S hS X.1).over U)
    (SmallEtale.chartLocalizationEquivalence B S hS X.1 U).functor
    (chartStructureRingSheaf B S hS X U)
    ((structureRingSheaf B S hS X).over U)
    (isContinuous_chartLocalization_chartSpace B S hS X U)
    (𝟙 _)).obj (M.over U)

/-- The restriction of `M` to the small étale site of a chart is quasi-coherent if and only if that
to the localization is. -/
theorem isQuasicoherentOnSite_chartSmallEtaleRestriction_iff
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X)) (U : SmallEtale B S hS X.1) :
    (chartSmallEtaleRestriction B S hS X M U).IsQuasicoherentOnSite ↔
      (M.over U).IsQuasicoherentOnSite :=
  @DCAG.SheafOfModules.isQuasicoherentOnSite_reindex_iff _ _ _ _
    ((SmallEtale.topology B S hS X.1).over U)
    (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
    (SmallEtale.chartLocalizationEquivalence B S hS X.1 U)
    (isContinuous_chartLocalization_chartSpace B S hS X U)
    ((structureRingSheaf B S hS X).over U)
    (isDenseSubsite_chartLocalizationEquivalence_inverse B S hS X U)
    (M.over U)

/-- The restriction of a quasi-coherent `𝒪_X`-module to the small étale site of a chart is
quasi-coherent. -/
theorem isQuasicoherentOnSite_chartSmallEtaleRestriction
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (U : SmallEtale B S hS X.1) :
    (chartSmallEtaleRestriction B S hS X M U).IsQuasicoherentOnSite :=
  (isQuasicoherentOnSite_chartSmallEtaleRestriction_iff B S hS X M U).2
    (DCAG.SheafOfModules.isQuasicoherent_over M hM U)

end AlgebraicGeometry.Space

end
