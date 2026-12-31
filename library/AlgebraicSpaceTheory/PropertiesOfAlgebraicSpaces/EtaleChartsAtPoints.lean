/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AffineEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteCoproductLargeValued
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedIsoLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafConditionAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SingleDegreeFreeGeometricPoint
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.DerivedCategories.RightExactHomologyComparison
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.GroupoidSchemes.InvariantSubscheme.Basic
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.MoreOnGroupoidSchemes.GroupoidInverse
public import SchemeTheory.MoreOnGroupoidSchemes.OverPullback
public import SchemeTheory.Schemes.QuasiCoherent.AffineLocalFree

/-!
# Affine étale charts of algebraic spaces and their morphisms at a point

Every point of an algebraic space lies on an affine étale chart.  Near a point of `Y`, a morphism
`Y ⟶ Z` of algebraic spaces is a morphism between affine étale charts.

## Main results

* `AlgebraicGeometry.Space.exists_isAffine_isEtale_chartPoint`: a point of an algebraic space is the
  image of a point of an affine scheme étale over it.
* `AlgebraicGeometry.Space.exists_affine_etale_charts_over`: affine étale charts of a morphism at a
  point.

## References

* [Stacks Project, Tag 03FX](https://stacks.math.columbia.edu/tag/03FX),
  [Tag 03H4](https://stacks.math.columbia.edu/tag/03H4).

## Tags

algebraic space, étale chart, point
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Every point of an algebraic space is the image of a point of an affine scheme étale over it:
the space has a surjective étale cover by a disjoint union of affine schemes ([Stacks, Tag 03FX]).
This is AxiomMath's `exists_affine_etale_chart_at_point` for a point of the scheme and a morphism of
algebraic spaces. -/
theorem exists_isAffine_isEtale_chartPoint {X : AlgebraicSpaces B S hS} (x : points B S hS X.1) :
    ∃ (U : BigFppfOver B S hS) (a : yonedaSpace B S hS U ⟶ X)
      (u : (BigFppfOver.toScheme B S hS).obj U),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧ IsEtale B S hS a.hom ∧
        ChartPoint B S hS U a.hom u x := by
  obtain ⟨U, a, hU, ha, w, hw⟩ := exists_affine_etale_chart_at_point B S hS X.1 X.2 x
  exact ⟨U, ObjectProperty.homMk a, pointsToScheme B S hS U w, hU,
    (isEtale_iff_presheaf_of_yoneda B S hS _).2 ha, hw ▸ chartPoint_pointsToScheme B S hS U a w⟩

/-- **Affine étale charts of a morphism at a point**: for `v : Y ⟶ Z` and `y ∈ |Y|` there are
affine étale `s : h_U ⟶ Z` and `a : h_W ⟶ Y` and a morphism `g : W ⟶ U` over `v`, with a point of
`h_W` over `y` ([Stacks, Tag 03FX], [Stacks, Tag 03H4]).  The chart of `Z` is AxiomMath's
`exists_affine_etale_chart_at_point`, its lift to `Y` is
`exists_affine_smallEtale_chart_lift`. -/
theorem exists_affine_etale_charts_over {Y Z : AlgebraicSpaces B S hS} (v : Y ⟶ Z)
    (y : points B S hS Y.1) :
    ∃ (U W : BigFppfOver B S hS) (s : yoneda.obj U ⟶ Z.1) (a : yoneda.obj W ⟶ Y.1) (g : W ⟶ U)
      (w : points B S hS (yoneda.obj W)),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧
      IsAffine ((BigFppfOver.toScheme B S hS).obj W) ∧
      IsEtale B S hS s ∧ IsEtale B S hS a ∧ a ≫ v.hom = yoneda.map g ≫ s ∧
      pointsMap B S hS _ a w = y := by
  obtain ⟨U, s, hUa, hs, hy⟩ :=
    exists_affine_etale_chart_at_point B S hS Z.1 Z.2 (pointsMap B S hS Y.1 v.hom y)
  obtain ⟨W, g, ⟨w, hw⟩, hWa, hg⟩ :=
    exists_affine_smallEtale_chart_lift v ⟨CostructuredArrow.mk s, hs⟩ y hy
  exact ⟨U, W.1.left, s, W.1.hom, g, w, hUa, hWa, isEtale_of_presheaf_etale B S hS hs,
    isEtale_of_presheaf_etale B S hS W.property, congrArg (·.hom) hg, hw⟩

end AlgebraicGeometry.Space
