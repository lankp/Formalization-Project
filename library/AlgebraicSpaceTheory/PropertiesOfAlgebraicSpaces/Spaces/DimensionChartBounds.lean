/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DimensionChartBounds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseCohomology
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GenericRationalFunctions
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.IntegralClosedImage
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.ProperPullbackSquare
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubmoduleColimitNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleFlatBaseChangeQuasicoherent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedMorphismDescent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedPoints
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ModulesOnSpaces
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperYoneda
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Presentation.Points
public import AlgebraicSpaceTheory.ResolutionOfSurfacesRevisited.Spaces.SurfaceTransfer.SingularPointNeighborhoods
public import Preliminaries.CommutativeAlgebra.Localization.LocalizedModuleTwoStep
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.Induction
public import SchemeTheory.MoreOnMorphisms.Topologies.Etale.FiniteFreeDominationAffine

/-!
# Bounds on the dimension of an algebraic space through étale charts

The dimension of an algebraic space `F` at a point is that of an étale chart at a point above it,
and the dimension of `F` is the supremum of those at its points ([Stacks, Tags 04N5 and 04N6]). So
the dimension of the scheme of an étale chart bounds that of `F` at the points in the image of the
chart, and that of `F` if the chart is surjective.

## Main results

* `AlgebraicGeometry.Space.dimensionAtPoint_le_topologicalKrullDim_of_chart`: the dimension at a
  point is at most the dimension of an étale chart through it.
* `AlgebraicGeometry.Space.dimension_le_topologicalKrullDim_of_surjective`: the dimension of `F` is
  at most the dimension of an étale chart surjective on points.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)

/-- The dimension at a point is at most the dimension of an étale chart through it. -/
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
  refine iSup_le fun x ↦ ?_
  obtain ⟨q, hq⟩ := hs x
  obtain ⟨p, rfl⟩ := Quot.exists_rep q
  exact dimensionAtPoint_le_topologicalKrullDim_of_chart B S hS hF x U a ha p hq

end AlgebraicGeometry.Space
