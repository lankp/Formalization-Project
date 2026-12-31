/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DisjointUnion/Covering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleAtlasCriterion
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionSurjectiveOnPointsIso
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.Fppf
public import AlgebraicSpaceTheory.FormalAlgebraicSpaces.EtaleSurjectiveBaseChange
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Quotients.ChartRelation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Flatness.Flattening.LimitPreserving
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ImageOnPoints
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RationalMaps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparatedEqualizer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtalePointwiseCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RationalFunctions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Surjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionCoverRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsInducingTransfer
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.ElementaryDistinguishedSquareGluing
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoproductEtaleCovering
public import Preliminaries.Categories.Limits.ColimitOfPushouts
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelationSheaves
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis
public import Preliminaries.SheavesOnSpaces.Limits.DescendOpens
public import Preliminaries.SheavesOnSpaces.Limits.GermPullbackComparison
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeComposite
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Descent.DescentDatumLegsPreimage
public import SchemeTheory.Descent.RestrictOpenDescended
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.GroupoidSchemes.OverField.GroupoidPullbackDiagram
public import SchemeTheory.GroupoidSchemes.Stabilizer.EquivalenceRelationTrivial
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionStabilizer
public import SchemeTheory.MoreOnGroupoidSchemes.Groupoids.FieldExtensionFiber
public import SchemeTheory.MoreOnGroupoidSchemes.Groupoids.OverField.Morphisms.StabilizerDimension
public import SchemeTheory.MoreOnGroupoidSchemes.MaxSliceQuasiFinite
public import SchemeTheory.MoreOnGroupoidSchemes.MaximalLocus
public import SchemeTheory.MoreOnGroupoidSchemes.QuasiFiniteSlice
public import SchemeTheory.MoreOnGroupoidSchemes.ReachMapCoproduct
public import SchemeTheory.MoreOnGroupoidSchemes.RelativeDimensionLocus
public import SchemeTheory.MoreOnMorphisms.Groupoids.Slicing.MaximalSlice
public import SchemeTheory.MoreOnMorphisms.Witnesses
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Composite
public import SchemeTheory.MorphismsOfSchemes.NormalizationQuotient.Defs
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSheafQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.Smooth.EtaleAffineSpace
public import SchemeTheory.MorphismsOfSchemes.Smooth.LocusBaseChange
public import SchemeTheory.PropertiesOfSchemes.QuasiAffine
public import SchemeTheory.Schemes.OpensTopIsoNaturality
public import SchemeTheory.Schemes.ResidueFieldEvaluation
public import SchemeTheory.Varieties.Defs.BaseFieldUniqueness
public import SchemeTheory.Varieties.SmoothOverField.SeparableClosedPoints

/-!
# The summands of a disjoint union of algebraic spaces

Let the algebraic space `Z` over `S` be the coproduct of the algebraic spaces `X i` in the
sheaves of sets on the big fppf site of `S`.  The inclusions `X i ⟶ Z` are open immersions and form
an étale covering.

## Main results

* `AlgebraicGeometry.Space.isOpenImmersion_cofanInj_of_isColimit`
* `AlgebraicGeometry.Space.isEtaleCovering_cofanInj_of_isColimit`

## References

* [Stacks Project, Tag 0F15](https://stacks.math.columbia.edu/tag/0F15)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {ι : Type u} {X : ι → AlgebraicSpaces B S hS} {Z : AlgebraicSpaces B S hS}
  {j : ∀ i, X i ⟶ Z}
  (hc : IsColimit (Cofan.mk ((algebraicSpacesToSheaf B S hS).obj Z)
    fun i ↦ (algebraicSpacesToSheaf B S hS).map (j i)))

include hc

/-- The inclusions into a disjoint union of algebraic spaces are open immersions. -/
theorem isOpenImmersion_cofanInj_of_isColimit (i : ι) : IsOpenImmersion B S hS (j i).hom :=
  coproductIncl_isOpenImmersion B S hS _ _ _ hc i

/-- The inclusions into a disjoint union of algebraic spaces form an étale covering. -/
theorem isEtaleCovering_cofanInj_of_isColimit :
    IsEtaleCovering B S hS (fun i ↦ (X i).1) (fun i ↦ (j i).hom) :=
  Space.isEtaleCovering_of_isColimit_cofan (fun i ↦ (X i).2) Z.2 _ hc

/-- The inclusions into a disjoint union of algebraic spaces are étale. -/
theorem isEtale_cofanInj_of_isColimit (i : ι) : IsEtale B S hS (j i).hom :=
  (isEtaleCovering_cofanInj_of_isColimit hc).etale i

end AlgebraicGeometry.Space
