/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CodimensionOneChartInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.LocalAtTarget
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoverSideConditions
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.MinimalDegreeFibreBound
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.QuasiAffineAndImmersion
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Groupoids.FiniteFlatQuotient.FppfQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientCharts
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.MonomorphicFieldRepresentative
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation.Surjective
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SchematicLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedTfae
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FiniteProperQuasiFinite
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleOpenOnPoints
public import SchemeTheory.Varieties.GeometricFieldChange.QuasiFiniteCodimensionOne
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericallyFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ImmersionDenseOpenInSchemeTheoreticImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceOfRepresentable
public import Mathlib.Topology.LocallyClosed
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Ideal.Height
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import Preliminaries.CommutativeAlgebra.QuasiFinite.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedSchematicLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.SmoothMonomorphismOpenImmersion
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Steps of the proof of Stacks 0ADD

Stacks 0ADD says that a point of codimension at most one on a locally Noetherian separated
algebraic space has an open neighbourhood which is a scheme. Its proof inducts on the degree of
an étale chart `v : h_V ⟶ Z` at the codimension-zero points, for a chart which is immersed, over
`Z`, in a proper representable morphism `q : Q ⟶ Z`. This file proves the steps of that induction;
the induction itself and Stacks 0ADD are in
`StacksFrontier/AlgebraicGeometry/Spaces/CodimensionOneSchematicLocus.lean`, and no Stacks tag is
registered here.

Write `Y` for the scheme-theoretic image of `h_V` in `Q`, `p : Y ⟶ Z` for its morphism to `Z`, and
`j : h_V ⟶ Y` for the canonical morphism, a dense open immersion by Stacks 088G.

## Implementation notes

The graph of `j` is closed in `h_V ×_Z Y` by Stacks 03KO, because `p` is separated, and open
because it is an étale monomorphism. At a field-valued point `ξ` of `Y` of codimension zero, `ξ`
factors through `j` (a quasi-compact morphism reaches the codimension-zero points of its
scheme-theoretic image), so the fibre of `h_V ×_Z Y ⟶ Y` at `ξ`, which is the fibre of `v` at
`ξ ≫ p`, is the disjoint union of the fibre of `W` and a section; the degrees are compared on
global sections over the field.

## References

* [Stacks Project, Tag 0ADD](https://stacks.math.columbia.edu/tag/0ADD)
* [Stacks Project, Tag 0AD2](https://stacks.math.columbia.edu/tag/0AD2)
* [Stacks Project, Tag 03KO](https://stacks.math.columbia.edu/tag/03KO)
* [Stacks Project, Tag 088G](https://stacks.math.columbia.edu/tag/088G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for pullbacks of presheaves on the big fppf site times out
/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
instance hasPullbacks_presheaf_CodimensionOneChartInduction
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

instance (priority := high) hasPullback_presheaf_CodimensionOneChartInduction
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

end AlgebraicGeometry.Space
