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
# Parasitic modules and the smooth objects (Stacks 07AR, part (1))

Let `𝒳` be an algebraic stack and let `F` be an `𝒪_𝒳`-module on `𝒳_étale`. **Stacks 07AR**
part (1) says that if `F` has the flat base change property of **Stacks 0762** then `F` is
parasitic (**Stacks 0773**) exactly when its restriction to the lisse-étale site vanishes, that
is exactly when its modules of sections vanish at every *smooth* object of `𝒳`.

Both directions are read at the sections:

* a smooth object is flat, so a parasitic module vanishes at it;
* conversely, a module vanishing at the smooth objects vanishes at an object `z` as soon as `z`
  is covered, in the étale topology, by one arrow out of an object lying over a *flat* morphism
  of schemes above a smooth object — the flat base change property then identifies the
  restriction of `F` below that object with the pullback of a vanishing restriction.

The geometric input of the second direction is
`AlgebraicGeometry.Stack.exists_covering_flat_arrow_of_flatObject`: every *flat* object of an
algebraic stack admits such a covering arrow.

## Implementation notes

The Stacks project proves the second direction by faithful flatness of the pullback on the small
étale sites. Here it uses only the primed 2-fibre product of **Stacks 07AK** — whose atlas has its
`𝒳`-component flat over the scheme of a smooth atlas — together with the étale refinement of a
smooth surjective morphism (**Stacks 055V**).

## References

* [Stacks Project, Tag 055V](https://stacks.math.columbia.edu/tag/055V)
* [Stacks Project, Tag 0762](https://stacks.math.columbia.edu/tag/0762)
* [Stacks Project, Tag 0773](https://stacks.math.columbia.edu/tag/0773)
* [Stacks Project, Tag 0787](https://stacks.math.columbia.edu/tag/0787)
* [Stacks Project, Tag 07AK](https://stacks.math.columbia.edu/tag/07AK)
* [Stacks Project, Tag 07AR](https://stacks.math.columbia.edu/tag/07AR)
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
