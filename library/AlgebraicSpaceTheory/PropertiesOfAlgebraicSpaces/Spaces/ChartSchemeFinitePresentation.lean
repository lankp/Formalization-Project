/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSchemeFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFinitenessEtaleChart
public import Preliminaries.ModulesOnSites.Stacks.ChartLocalRestrictionIdentification
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationSiteEquivalence

/-!
# Finite presentation across the chart-scheme identification

The slice at an étale chart `W` of the small étale site of an algebraic space `U` is the small
étale site of the scheme underlying `W`, by
`AlgebraicGeometry.Space.chartSchemeEquivalence` — Stacks 04M0 after Stacks 03ED — and the two
structure sheaves agree on the nose, by
`AlgebraicGeometry.Space.chartSchemeEquivalence_ringSheaf`.  This file transports finite
presentation of modules across that identification, so that a statement about a module on the
slice at a chart can be read as a statement about a module on a *scheme*, where the results of
Descent, Chapter 35 apply.

The transport itself is `DCAG.SheafOfModules.isFinitePresentation_reindex_iff`, the
finite-presentation clause 03DL (7) of Modules on Sites, Lemma 03DM.  What this file supplies is
the sheafification data that lemma consumes on both sides of the identification:

* on the small étale site of a *scheme*, the slices were not previously known to admit
  sheafification; they do, because a slice of an essentially small category is essentially
  small and `AlgebraicGeometry.SmallEtale.essentiallySmall` makes the site essentially small;
* on the slice at a chart the data is already available, but at the spelling
  `(𝒪_U-site).J.over W` rather than at `((𝒪_U-site).over W).J`, which is the spelling a module
  on the slice carries.  The two topologies are equal by `rfl`, but instance search does not
  unfold `AlgebraicGeometry.Space.smallEtaleRingedSite`, so each datum is restated.

## Implementation notes

The chart is taken at the spelling `(smallEtaleRingedSite B S hS U.1 U.2).C` rather than at
`AlgebraicGeometry.Space.SmallEtale`, because that is the spelling under which the slice
sheafification instances of
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFinitenessEtaleChart` and the
module-level
predicates are found.  `AlgebraicGeometry.Space.chartSchemeIdentification` names the
chart-scheme equivalence with its codomain written out at that spelling, which fixes the
category instance on `Over W`
once; writing `AlgebraicGeometry.Space.chartSchemeEquivalence` directly leaves the instance to
be synthesized from a metavariable and it is not found.  For the same reason the instances
restated here are handed to
`DCAG.SheafOfModules.isFinitePresentation_reindex_iff` from the local context rather than left
to instance search, which resolves that lemma's binders before its site arguments are assigned.

## References

* [Stacks Project, Tag 03DM](https://stacks.math.columbia.edu/tag/03DM)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.SmallEtale

variable (E : BigEtaleSite.{u}) (T : Scheme.{u}) (hT : E.Contains T)

/-- A slice of the small étale site of a scheme is essentially small, because a slice of an
essentially small category is. -/
instance schemeSmallEtale_essentiallySmall_over (X : AlgebraicGeometry.SmallEtale E T hT) :
    EssentiallySmall.{u} (Over X) :=
  inferInstanceAs (EssentiallySmall.{u} (CostructuredArrow (𝟭 _) X))

/-- Abelian presheaves on a slice of the small étale site of a scheme have a sheafification. -/
instance schemeSmallEtale_hasSheafify_over (X : AlgebraicGeometry.SmallEtale E T hT) :
    HasSheafify ((AlgebraicGeometry.SmallEtale.topology E T hT).over X) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- On a slice of the small étale site of a scheme the local equivalences of abelian presheaves
are exactly the locally bijective morphisms. -/
instance schemeSmallEtale_wEqualsLocallyBijective_over (X : AlgebraicGeometry.SmallEtale E T hT) :
    ((AlgebraicGeometry.SmallEtale.topology E T hT).over X).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  .ofEssentiallySmall _

end AlgebraicGeometry.SmallEtale

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (U : AlgebraicSpaces B S hS) (W : (smallEtaleRingedSite B S hS U.1 U.2).C)

/-- Sheafification on the slice at a chart, at the spelling that reads the slice of the small
étale ringed site as a ringed site in its own right. -/
instance hasWeakSheafify_chartSlice :
    HasWeakSheafify ((smallEtaleRingedSite B S hS U.1 U.2).over W).J AddCommGrpCat.{u} :=
  inferInstanceAs (HasWeakSheafify ((smallEtaleRingedSite B S hS U.1 U.2).J.over W)
    AddCommGrpCat.{u})

/-- The agreement of local equivalences with locally bijective morphisms on the slice at a
chart, in the same slice-as-a-ringed-site spelling. -/
instance wEqualsLocallyBijective_chartSlice :
    ((smallEtaleRingedSite B S hS U.1 U.2).over W).J.WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  inferInstanceAs (((smallEtaleRingedSite B S hS U.1 U.2).J.over W).WEqualsLocallyBijective
    AddCommGrpCat.{u})

end AlgebraicGeometry.Space

end
