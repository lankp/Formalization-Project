/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/IntegralClosedSubspaceMaps.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.Decent.IntegralClosedSubspaces
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.WeilDivisor
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.GenericPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartGeneralizations
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ZariskiLocallyQuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceDescent
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.Germ.TranscendenceDegreeFinite
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion

/-!
# Integral closed subspaces and their images

An irreducible closed set of points of a decent algebraic space `X` carries a unique reduced closed
subspace, and this subspace is integral (Stacks 03IQ, 0ENF).  For a morphism `j : U ⟶ X` an integral
closed subspace of `U` thus has a closure of its image, an integral closed subspace of `X`.

## Main definitions

* `AlgebraicGeometry.Space.integralClosedSubspaceOfPoints`: the integral closed subspace on an
  irreducible closed set of points.
* `AlgebraicGeometry.Space.IntegralClosedSubspace.closureImage`: the closure of the image of an
  integral closed subspace.

## Main results

* `AlgebraicGeometry.Space.isClosedEmbedding_pointsMap_of_isClosedImmersion`: a closed immersion is
  a closed embedding on points.

## References

* [Stacks Project, Tag 03IQ](https://stacks.math.columbia.edu/tag/03IQ)
* [Stacks Project, Tag 03KF](https://stacks.math.columbia.edu/tag/03KF)
* [Stacks Project, Tag 0ABJ](https://stacks.math.columbia.edu/tag/0ABJ)
* [Stacks Project, Tag 0EDX](https://stacks.math.columbia.edu/tag/0EDX)
* [Stacks Project, Tag 0ENF](https://stacks.math.columbia.edu/tag/0ENF)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

section OfPoints

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The integral closed subspace of a decent algebraic space supported on an irreducible closed set
of points: the reduced closed subspace with that set of points
(`AlgebraicGeometry.Space.reducedClosedSubspace`). -/
noncomputable def integralClosedSubspaceOfPoints (hX : IsAlgebraicSpace B S hS X)
    (hXdec : IsDecentSpace B S hS X) (T : IrreducibleCloseds (points B S hS X)) :
    IntegralClosedSubspace B S hS X where
  subspace := reducedClosedSubspace B S hS X hX (T : Set (points B S hS X)) T.isClosed
  isClosedSubspace :=
    isClosedSubspace_reducedClosedSubspace B S hS X hX (T : Set (points B S hS X)) T.isClosed
  isIntegralSpace := by
    have hcl := isClosedSubspace_reducedClosedSubspace B S hS X hX
      (T : Set (points B S hS X)) T.isClosed
    have hpts := range_pointsMap_ι_reducedClosedSubspace B S hS X hX
      (T : Set (points B S hS X)) T.isClosed
    refine ⟨hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS X hX
        (T : Set (points B S hS X)) T.isClosed,
      isDecentSpace_of_relativelyRepresentable B S hS hcl.1 _ hcl.2.1 hXdec, ?_⟩
    exact ((isEmbedding_pointsMap_of_isImmersion B S hS hX _
        (isImmersion_of_isClosedImmersion B S hS hcl.2)).toHomeomorph.trans
      (Homeomorph.setCongr hpts)).irreducibleSpace_iff.2 (Subtype.irreducibleSpace T.isIrreducible)

/-- The set of points of the integral closed subspace on `T` is `T`. -/
@[simp]
theorem subspacePointSet_integralClosedSubspaceOfPoints (hX : IsAlgebraicSpace B S hS X)
    (hXdec : IsDecentSpace B S hS X) (T : IrreducibleCloseds (points B S hS X)) :
    subspacePointSet B S hS X (integralClosedSubspaceOfPoints B S hS hX hXdec T).subspace =
      (T : Set (points B S hS X)) :=
  range_pointsMap_ι_reducedClosedSubspace B S hS X hX (T : Set (points B S hS X)) T.isClosed

end OfPoints

section Pushforward

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A closed immersion into an algebraic space is a closed embedding on points.  This is part of
Stacks 0ABJ and 04CD. -/
theorem isClosedEmbedding_pointsMap_of_isClosedImmersion (hX : IsAlgebraicSpace B S hS X)
    {i : Y ⟶ X} (hi : IsClosedImmersion B S hS i) :
    Topology.IsClosedEmbedding (pointsMap B S hS Y i) :=
  ⟨isEmbedding_pointsMap_of_isImmersion B S hS hX i
      (isImmersion_of_isClosedImmersion B S hS hi),
    isClosed_range_pointsMap_of_isClosedImmersion B S hS hX i hi⟩

end Pushforward

section ClosureImage

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X U : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The closure in `|X|` of the image of an integral closed subspace of `U` under `j : U ⟶ X`, as an
irreducible closed set. -/
noncomputable def IntegralClosedSubspace.closurePoints (j : U ⟶ X)
    (W : IntegralClosedSubspace B S hS U) : IrreducibleCloseds (points B S hS X) where
  carrier := closure (pointsMap B S hS U j '' subspacePointSet B S hS U W.subspace)
  isIrreducible' :=
    ((isIrreducible_range_pointsMap_integralClosedSubspace B S hS W).image _
      (continuous_pointsMap B S hS j).continuousOn).closure
  isClosed' := isClosed_closure

/-- The closure of the image of an integral closed subspace of `U` under `j : U ⟶ X`, as an integral
closed subspace of `X`. -/
noncomputable def IntegralClosedSubspace.closureImage (hX : IsAlgebraicSpace B S hS X)
    (hXdec : IsDecentSpace B S hS X) (j : U ⟶ X) (W : IntegralClosedSubspace B S hS U) :
    IntegralClosedSubspace B S hS X :=
  integralClosedSubspaceOfPoints B S hS hX hXdec
    (IntegralClosedSubspace.closurePoints B S hS j W)

/-- The set of points of `closureImage` is the closure of the image of the set of points. -/
@[simp]
theorem IntegralClosedSubspace.subspacePointSet_closureImage (hX : IsAlgebraicSpace B S hS X)
    (hXdec : IsDecentSpace B S hS X) (j : U ⟶ X) (W : IntegralClosedSubspace B S hS U) :
    subspacePointSet B S hS X
        (IntegralClosedSubspace.closureImage B S hS hX hXdec j W).subspace =
      closure (pointsMap B S hS U j '' subspacePointSet B S hS U W.subspace) :=
  subspacePointSet_integralClosedSubspaceOfPoints B S hS hX hXdec _

end ClosureImage

end AlgebraicGeometry.Space
