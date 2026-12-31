/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Pushouts/FormalGlueingAffineSituation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.SeparatedQuasiFiniteEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ClosedSubspaceRange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GeometricallyConnected
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.FlatRelationQuotient
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.QuasiAffineClosedInFinitePresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.SubspacePreimageIsoCriterion
public import Preliminaries.Categories.FiberedCategory.CategoryOfElements
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoids.Split
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical

/-!
# Represented closed immersions

## Main results

* `AlgebraicGeometry.Space.mono_yoneda_map_of_isClosedImmersion`: a closed immersion in a big fppf
  site represents a monomorphism of presheaves

## References

* [Stacks Project, Tag 0AEV](https://stacks.math.columbia.edu/tag/0AEV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The morphism of presheaves represented by a closed immersion is a monomorphism. -/
theorem mono_yoneda_map_of_isClosedImmersion {W U : BigFppfOver B S hS} (ι : W ⟶ U)
    (hι : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map ι)) :
    Mono (yoneda.map ι) :=
  mono_of_isClosedImmersion B S hS _
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      (@AlgebraicGeometry.IsClosedImmersion.{u}) ι).2 hι)

end AlgebraicGeometry.Space
