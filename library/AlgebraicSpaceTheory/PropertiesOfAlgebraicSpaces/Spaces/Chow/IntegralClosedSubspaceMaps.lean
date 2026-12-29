/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/IntegralClosedSubspaceMaps.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.Cycles
public import SchemeTheory.Descent.Germ.TranscendenceDegreeFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeChart
public import Preliminaries.Topology.Dimension.Catenary
public import Preliminaries.Topology.Dimension.DimensionFunctionCatenary
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import Preliminaries.Topology.Dimension.DimensionFunction
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableImpliesFiniteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Sober
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ZariskiLocallyQuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresSchemes
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.QuasiCompactPointsFiniteFibres
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelativeDimensionFunction
public import Preliminaries.Topology.Sober.Defs

/-!
# Integral closed subspaces under immersions

An irreducible closed set of points of a decent algebraic space `X` over `S` carries a unique
reduced closed subspace structure, and that subspace is integral; this gives the integral
closed subspace of `X` attached to an irreducible closed set of points, as data rather than as
a witness to the surjectivity statement of Stacks 0ENF.

Two maps between integral closed subspaces are built from it. Along a closed immersion
`i : Y ⟶ X` an integral closed subspace of `Y` is carried to the integral closed subspace of
`X` on its image, which is again irreducible and closed. Along an arbitrary morphism
`j : U ⟶ X` an integral closed subspace of `U` is carried to the integral closed subspace of
`X` on the closure of its image. Both preserve the δ-dimension of Stacks 0EDX, because the
generic point is carried to a generic point and the dimension function of Situation 0EDT does
not see an immersion.

## Main definitions

* `AlgebraicGeometry.Space.integralClosedSubspaceOfPoints`: the integral closed subspace on an
  irreducible closed set of points.
* `AlgebraicGeometry.Space.IntegralClosedSubspace.closureImage`: the closure of the image of an
  integral closed subspace along a morphism.

## Main results

* `AlgebraicGeometry.Space.subspacePointSet_integralClosedSubspaceOfPoints` and
  `AlgebraicGeometry.Space.eq_integralClosedSubspaceOfPoints`: the point set of the subspace is
  the given set, and the subspace is the only integral closed subspace with that point set.
* `AlgebraicGeometry.Space.IntegralClosedSubspace.subspacePointSet_closureImage`,
  `AlgebraicGeometry.Space.IntegralClosedSubspace.injective_closureImage` and
  `AlgebraicGeometry.Space.IntegralClosedSubspace.deltaDimension_closureImage`: the same for the
  second map.

## Implementation notes

The construction of the subspace is that of the surjectivity half of Stacks 0ENF: the reduced
closed subspace of Stacks 03IQ on the given set of points, reduced and closed by Stacks 03IQ
itself, decent by Stacks 03KF because its inclusion is representable, and with irreducible
point space because the Stacks 0ABJ embedding makes that space homeomorphic to the given
irreducible set. Decency of the ambient space is the only hypothesis that is not automatic, and
for a good algebraic space over the base of Situation 0EDT it is
`AlgebraicGeometry.Space.BaseSpaceDimensionSituation.isDecentSpace_of_isGood`.

Uniqueness, `AlgebraicGeometry.Space.eq_integralClosedSubspaceOfPoints`, is
`AlgebraicGeometry.Space.injective_integralClosedSubspaceSupport` and needs no decency; it is
what makes both maps below injective, since each is described by its effect on point sets.

The two maps are not stated with the same hypotheses on the morphism because they need
different amounts of it: the image of a closed set under a closed immersion is closed, so no
closure is needed there, whereas for the second map the morphism is arbitrary and the closure
is taken. Injectivity of the second needs the morphism to be an immersion, so that a closed
subset of the source is recovered from the closure of its image by intersecting with the
image.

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

/-- The integral closed subspace of a decent algebraic space over `S` supported on an
irreducible closed set of points: the reduced closed subspace of Stacks 03IQ on that set. -/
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

/-- The point set of the integral closed subspace attached to an irreducible closed set of
points is that set. -/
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

/-- The map on points of a closed immersion into an algebraic space over `S` is a closed
embedding: it is an embedding by Stacks 0ABJ and its image is closed by Stacks 04CD. -/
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

/-- The closure of the image of the point set of an integral closed subspace of `U` under a
morphism `j : U ⟶ X`, as an irreducible closed subset of `|X|`. -/
noncomputable def IntegralClosedSubspace.closurePoints (j : U ⟶ X)
    (W : IntegralClosedSubspace B S hS U) : IrreducibleCloseds (points B S hS X) where
  carrier := closure (pointsMap B S hS U j '' subspacePointSet B S hS U W.subspace)
  isIrreducible' :=
    ((isIrreducible_range_pointsMap_integralClosedSubspace B S hS W).image _
      (continuous_pointsMap B S hS j).continuousOn).closure
  isClosed' := isClosed_closure

/-- The closure of the image of an integral closed subspace of `U` along a morphism
`j : U ⟶ X`, as an integral closed subspace of `X`. -/
noncomputable def IntegralClosedSubspace.closureImage (hX : IsAlgebraicSpace B S hS X)
    (hXdec : IsDecentSpace B S hS X) (j : U ⟶ X) (W : IntegralClosedSubspace B S hS U) :
    IntegralClosedSubspace B S hS X :=
  integralClosedSubspaceOfPoints B S hS hX hXdec
    (IntegralClosedSubspace.closurePoints B S hS j W)

/-- The point set of the closure of the image of an integral closed subspace is the closure of
the image of its point set. -/
@[simp]
theorem IntegralClosedSubspace.subspacePointSet_closureImage (hX : IsAlgebraicSpace B S hS X)
    (hXdec : IsDecentSpace B S hS X) (j : U ⟶ X) (W : IntegralClosedSubspace B S hS U) :
    subspacePointSet B S hS X
        (IntegralClosedSubspace.closureImage B S hS hX hXdec j W).subspace =
      closure (pointsMap B S hS U j '' subspacePointSet B S hS U W.subspace) :=
  subspacePointSet_integralClosedSubspaceOfPoints B S hS hX hXdec _

end ClosureImage

end AlgebraicGeometry.Space

end
