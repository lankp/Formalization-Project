/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/RestrictionUnivLE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import Preliminaries.CohomologyOfSheaves.CompactSubset.CohomologyOfClosedMap
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.PushforwardInjectives
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Restriction of abelian sheaves to a subset, in a coefficient universe of its own

Let `X` be a topological space and `Z ⊆ X` a subset. The inverse image of abelian sheaves along
the inclusion `Z → X` is available in the library only with the coefficient universe pinned to
the universe of the space: `TopCat.Sheaf.pullback` is declared for `X Y : TopCat.{w}` with
`[Category.{w} A]`, so `A = AddCommGrpCat.{t}` forces the spaces into `TopCat.{t}`. At
the shape the derived clause of [Stacks, Tag 0DCU] has — spaces in `TopCat.{u}`, coefficients
`AddCommGrpCat.{max (u + 1) v}` — writing the restriction fails with

```
failed to synthesize instance of type class
  Category.{u, max (u + 2) (v + 1)} AddCommGrpCat
```

This file removes the pinning. Mathlib's site-level `Functor.sheafPullback` has no such
constraint, and `TopCat.Sheaf.pullback A f` is *by definition*
`(Opens.map f).sheafPullback A _ _`, so the general construction specialises to Mathlib's with
no isomorphism to mediate: `restrictionFunctorUnivLE_eq_pullback` is `rfl`. Left exactness at mixed
universes comes from
`DCAG.Topology.preservesFiniteLimits_sheafPullbackOpensMap`.

Sheafification, which both the construction and its left exactness need, is available at mixed
universes with no new work: `DCAG.SheafOfModules.coefficientSheafification` already supplies
`HasSheafify J AddCommGrpCat.{t}` for any site dominated by `t`, and `Opens X` for
`X : TopCat.{s}` is dominated by `t` whenever `UnivLE.{s, t}`. That instance is what makes these
statements non-vacuous; without it the mixed-universe sheaf category is not even known to be
abelian. The pinned restatement
`DCAG.Topology.LocallyQuasiCompactZariskiSituation.hasSheafify_opens`, for an object of a
locally quasi-compact Zariski situation at the coefficient universe `max (u + 1) v`, is therefore
not needed here.

## Main definitions

All in the namespace `DCAG.Topology`.

## Main results

* `hasSheafify_opens`, `isGrothendieckAbelian_sheafOpens`, `enoughInjectives_sheafOpens`,
  `hasExt_sheafOpens`, `hasInjectiveResolutions_sheafOpens`: the mixed-universe category of
  abelian sheaves on a space is Grothendieck abelian, has enough injectives and injective
  resolutions, and has `Ext`-groups in the coefficient universe itself. These are what keep the
  mixed-universe statements here from being vacuous: the `Ext` index in particular is
  *not* `CategoryTheory.HasExt.standard`'s.
* `preservesFiniteLimits_restrictionFunctorUnivLE`: the restriction is left exact at mixed
  universes.

## Implementation notes

The dominance hypothesis is `UnivLE.{s, t}`, the form
`Preliminaries.CohomologyOnSites.LocallyQuasiCompact.PushforwardInjectives` already
uses and which holds unconditionally at `t = max (s + 1) v`.

These declarations carry no tag. Stacks 0DCU has eight claim-sites and the covering set of the
tag is not complete until all of them are in the library.

## References

* [Stacks Project, Tag 09V3](https://stacks.math.columbia.edu/tag/09V3)
* [Stacks Project, Tag 0DCU](https://stacks.math.columbia.edu/tag/0DCU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat

namespace DCAG.Topology

universe t s

noncomputable section

/-- **Sheafification of abelian presheaves on the opens of a space, in any dominating coefficient
universe.** This is `DCAG.SheafOfModules.coefficientSheafification` at the site `Opens X`. It is
restated here because the general instance is *not found by instance search* at a coefficient
universe of the form `max s t`: the library also carries
`DCAG.CotangentComplex.hasSheafifyAddCommGrpCat`, of shape `HasSheafify J AddCommGrpCat.{max u
v w}`, and unifying `max s t` with `max s ?w` leaves an unsolvable universe constraint. Writing
the coefficient universe as a variable of its own rather than a `max` makes the search succeed. -/
instance hasSheafify_opens (X : TopCat.{s}) [UnivLE.{s, t}] :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{t} :=
  DCAG.SheafOfModules.coefficientSheafification (Opens.grothendieckTopology X)

/-- **Abelian sheaves on a space form a Grothendieck abelian category at the size of their own
homs, in any coefficient universe dominating the space.** `Opens X` is essentially `t`-small, so
this is `CategoryTheory.Sheaf.isGrothendieckAbelian_of_essentiallySmall`; the pinned instance
`CategoryTheory.Sheaf.instIsGrothendieckAbelian` cannot be used, because it asks for
`IsGrothendieckAbelian.{s} AddCommGrpCat.{t}`, whose `LocallySmall.{s}` field is false for
`s < t`. -/
theorem isGrothendieckAbelian_sheafOpens (X : TopCat.{s}) [UnivLE.{s, t}] :
    IsGrothendieckAbelian.{t} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{t}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{t} _ _

/-- **`Ext`-groups of abelian sheaves on a space exist in the coefficient universe itself**, for
any coefficient universe dominating the space. This is the hypothesis
`DCAG.Cohomology.FreeYonedaUnivLE.cohomologyPresheaf` needs in order to take its values in the
coefficients rather than one universe up, and it is *not* supplied by
`CategoryTheory.HasExt.standard`, which gives the index `max (objects) (homs)` — one universe too
big. It comes instead from Grothendieck abelianness at the index of the homs. -/
theorem hasExt_sheafOpens (X : TopCat.{s}) [UnivLE.{s, t}] :
    HasExt.{t} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{t}) :=
  have := isGrothendieckAbelian_sheafOpens.{t} X
  inferInstance

variable (X : TopCat.{s}) (Z : Set X)

/-- The preimage map of opens along the inclusion of a subset is a continuous functor of sites.
Mathlib proves this for every map of spaces, but as an instance whose `f` is explicit, so
instance search does not find it at a concrete map; it is therefore supplied by name here. The
library's other copy, in
`Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct`, is `private` and so
unavailable to a public declaration in another module. -/
instance isContinuous_opensMap_subsetInclusion :
    (Opens.map (DCAG.subsetInclusion X Z)).IsContinuous (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology (TopCat.of Z)) :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreserving_opens_map (DCAG.subsetInclusion X Z))
    (coverPreserving_opens_map (DCAG.subsetInclusion X Z))

/-- **The restriction to a subset is left exact at mixed universes.** This is
`DCAG.Topology.preservesFiniteLimits_sheafPullbackOpensMap` for the inclusion of `Z`. -/
instance preservesFiniteLimits_restrictionFunctorUnivLE [UnivLE.{s, t}] :
    PreservesFiniteLimits ((Opens.map (DCAG.subsetInclusion X Z)).sheafPullback
      AddCommGrpCat.{t} (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology (TopCat.of Z))) :=
  have _hX : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{t} :=
    DCAG.SheafOfModules.coefficientSheafification (Opens.grothendieckTopology X)
  have _hZ : HasSheafify (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{t} :=
    DCAG.SheafOfModules.coefficientSheafification (Opens.grothendieckTopology (TopCat.of Z))
  preservesFiniteLimits_sheafPullbackOpensMap.{t} (DCAG.subsetInclusion X Z)

end

end DCAG.Topology

end
