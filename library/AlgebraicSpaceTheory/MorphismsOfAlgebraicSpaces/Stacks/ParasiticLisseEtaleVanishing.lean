/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/ParasiticLisseEtaleVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import AlgebraicSpaceTheory.AlgebraicSpaces.Stacks.PresheafRepresentability
public import SchemeTheory.Descent.Stacks.Quasicoherent.Descent.AssociatedModuleColimits
public import Preliminaries.ModulesOnSites.Sheaf.PullbackEssentiallySmall
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatOpenOnPoints
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GeometricallyConnected
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.FlatRelationQuotient
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria
public import SchemeTheory.TopologiesOnSchemes.Etale.BaseChangeCommutation
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence
public import SchemeTheory.Descent.SmallEtaleRestrictionFinalSections
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicSheaves
public import Preliminaries.CohomologyOnSites.Cech.VanishingAlongAFunctor
public import Preliminaries.CohomologyOnSites.HigherDirectImage.AbelianHigherDirectImageSheafification
public import Preliminaries.SitesAndSheaves.Continuous.CoveringPullbacks
public import Preliminaries.SitesAndSheaves.VanishingOfDerivedSections
public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.FlatIsomorphism
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedTopoi

/-!
# Flat morphisms of representable algebraic spaces

## Main results

* `AlgebraicGeometry.Stack.isFlat_yoneda_map_iff`: a morphism of the big fppf category is a flat
  morphism of algebraic spaces exactly when the morphism of schemes underneath it is flat.

## References

* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u w m

namespace AlgebraicGeometry.Stack

variable (B : BigFppfSite.{u}) (E : BigEtaleSite.{u}) (h : E.cutoff = B.cutoff)
  (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The geometric input: a covering arrow out of an object flat over a smooth object -/

/-- **A morphism of the big fppf category of `S` is a flat morphism of algebraic spaces exactly
when the morphism of schemes underneath it is flat.**  This is the flat case of **Stacks 03MJ**
for a morphism of representable presheaves, the smooth case being
`AlgebraicGeometry.Space.isSmooth_yoneda_map_iff`. -/
theorem isFlat_yoneda_map_iff {U V : BigFppfOver B S hS} (j : U ⟶ V) :
    Space.IsFlat B S hS (yoneda.map j) ↔ Flat ((BigFppfOver.toScheme B S hS).map j) :=
  Space.holdsOnEveryEtaleChart_yoneda_map_iff B S hS Flat.isEtaleLocalOnSourceAndTarget j

end AlgebraicGeometry.Stack

end
