/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DimensionChartBounds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DimensionEtaleInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.Basic
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.OneAffineOpenStep
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.SeparatedFiniteType
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.ProperFlatBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Induction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClopenLiftOverHenselianPair
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartSystemMorphism
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseCohomology
public import AlgebraicSpaceTheory.ResolutionOfSurfacesRevisited.Spaces.SurfaceTransfer.SingularPointNeighborhoods

/-!
# Bounds on the dimension of an algebraic space through étale charts

The dimension of an algebraic space `F` at a point is the local dimension of any étale scheme
chart at a point above it (Stacks 04N5), and the dimension of `F` is the supremum of these
(Stacks 04N6).  This file records the two comparisons with the dimension of a chart which follow:

* the dimension of the scheme `U` of an étale chart `yoneda U ⟶ F` is at most the dimension of
  `F` (`AlgebraicGeometry.Space.topologicalKrullDim_le_dimension_of_etale`);
* if the chart is surjective on points, the dimension of `F` is at most that of `U`.

## Main results

* `AlgebraicGeometry.Space.dimensionAtPoint_le_topologicalKrullDim_of_chart`: the dimension at
  a point is at most the dimension of an étale chart through it.
* `AlgebraicGeometry.Space.dimension_le_topologicalKrullDim_of_surjective`: the dimension of `F`
  is at most the dimension of an étale chart surjective on points.

## References

* [Stacks Project, Tag 04N5](https://stacks.math.columbia.edu/tag/04N5)
* [Stacks Project, Tag 04N6](https://stacks.math.columbia.edu/tag/04N6)
* [Stacks Project, Tag 0B7I](https://stacks.math.columbia.edu/tag/0B7I)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)

/-- **The dimension at a point is at most the dimension of an étale chart through it.** -/
theorem dimensionAtPoint_le_topologicalKrullDim_of_chart (x : points B S hS F)
    (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F)
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (p : FieldValuedPoint B S hS (yoneda.obj U))
    (hp : pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U)) = x) :
    dimensionAtPoint B S hS F hF x ≤ topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) := by
  rw [dimensionAtPoint_eq_of_etale_chart B S hS F hF x U a ha p hp]
  exact topologicalKrullDimAt_le_topologicalKrullDim _

/-- **The dimension of an algebraic space is at most the dimension of an étale chart which is
surjective on points.** -/
theorem dimension_le_topologicalKrullDim_of_surjective (U : BigFppfOver B S hS)
    (a : yoneda.obj U ⟶ F)
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hs : Function.Surjective (pointsMap B S hS (yoneda.obj U) a)) :
    dimension B S hS F hF ≤ topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) := by
  refine iSup_le fun x => ?_
  obtain ⟨q, hq⟩ := hs x
  obtain ⟨p, rfl⟩ := Quot.exists_rep q
  exact dimensionAtPoint_le_topologicalKrullDim_of_chart B S hS hF x U a ha p hq

end AlgebraicGeometry.Space
