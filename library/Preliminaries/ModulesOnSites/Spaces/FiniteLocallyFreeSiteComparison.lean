/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteLocallyFreeSiteComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.RankLocalGenerators
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcompSlice
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence
public import Mathlib.CategoryTheory.Sites.CoversTop.Over
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank

/-!
# Finite local freeness under an equivalence of ringed sites

Stacks 03DM asserts that each local condition of Stacks 03DL is intrinsic to the ringed topos.
This file proves the finite-local-freeness clause, Stacks 03DL (2), and the rank clause of
Stacks 0409, for an equivalence of ringed topoi presented by an equivalence `e : C' ≌ C` of the
underlying ringed sites: a sheaf of modules on `(C, J, R)` is finite locally free, respectively
of rank `r`, exactly when its reindexing along `e` is, over the transported structure sheaf.

It also reconciles the rank clause of Stacks 0409, which asks for a covering of *every* object
of the site, with the rank condition of Stacks 01C6 (3), which asks for a covering of the
*terminal* object: on a ringed site whose slice topologies admit sheafification the two agree.

Finally, the slice form of Stacks 04M0 — postcomposition with an étale morphism of algebraic
spaces, read on the slices of the two small étale sites at a chart — is an equivalence of sites
in the dense-subsite sense, which is the hypothesis under which the transport above applies to
the small étale site of an algebraic space.

## Main definitions

* `AlgebraicGeometry.RingedSite.reindex` is the ringed site obtained by reindexing along an
  equivalence of sites, its structure sheaf being the direct image of the given one.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.isDenseSubsite_postcompOverInverse`: the slice comparison
  of Stacks 04M0 along an étale morphism of algebraic spaces is an equivalence of sites in the
  dense-subsite sense.

## Implementation notes

The reindexing functor is `SheafOfModules.pushforward (𝟙 (reindexRing J' e R))`, as for the
invariance of quasi-coherence, and the equivalence of module categories it belongs to is
`DCAG.SheafOfModules.reindexEquivalence`.  Everything here rests on two facts about that
equivalence, both known from the quasi-coherent case: it carries the unit module of `R` to the
unit module of the transported structure sheaf on the nose, and restriction to an object
commutes with it on the nose (`DCAG.SheafOfModules.over_reindex_eq`).  So a presentation of
a module as a coproduct of copies of the structure sheaf travels across by
`DCAG.SheafOfModules.isColimitCofanTransport` with both comparison isomorphisms taken to be the
identity, and the slice case is the same statement for the localized equivalence
`DCAG.SheafOfModules.overSiteEquivalence`.  The index type of the presentation is arbitrary,
so the unranked and the rank-`r` statements are two instances of one transport.

What is not formal is the transport of the *covering family*: a covering sieve of
`e.functor.obj U` pulls back to one of `U` by cocontinuity, and the members produced are the
images of the original ones under `e.inverse`, which forces the comparison of the restriction
to `e.functor.obj (e.inverse.obj (W i))` with the restriction to `W i` along the counit.  That
is `DCAG.SheafOfModules.isColimitCofanOver`, restriction of a finite presentation along a
morphism of the site.  Both covering transports are stated for an arbitrary predicate on the
objects of the site, since neither uses anything about finite local freeness.

`AlgebraicGeometry.RingedSite.reindex` is an abbreviation rather than a definition because the
hypotheses of the transport are typeclasses stated for the topology of the source site, and
instance search must see the topology of the reindexed site as that topology.

The comparison with Stacks 01C6 (3) goes through
`DCAG.SheafOfModules.isFiniteLocallyFreeOfRank_of_free_iso`, whose covering family is indexed
in the universe of the objects of the site, whereas the covering family supplied by Stacks 0409
is indexed in the maximum of the object and morphism universes.  The family is therefore
replaced by the subtype of objects over which the module is a coproduct of `r` copies of the
structure sheaf, which is indexed in the universe of the objects and still covers the terminal
object because it contains the given family.  In the converse direction the local generators of
Stacks 01C6 (3) give an isomorphism from a free module on an index type equivalent to `Fin r`,
and the isomorphism is formed from the explicit invertibility witness carried by
`SheafOfModules.LocalGeneratorsData.IsLocallyFreeData`.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DM](https://stacks.math.columbia.edu/tag/03DM)
* [Stacks Project, Tag 0409](https://stacks.math.columbia.edu/tag/0409)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w t

/-! ### The rank clause of Stacks 0409 under an equivalence of ringed sites -/

namespace AlgebraicGeometry.RingedSite

open DCAG.SheafOfModules

/-- The ringed site obtained from `X` by reindexing along an equivalence of sites `e : C' ≌ X.C`:
its underlying site is `(C', J')` and its structure sheaf is the direct image of that of `X`. -/
abbrev reindex (X : RingedSite.{u, v, w}) {C' : Type u} [Category.{v} C']
    (J' : GrothendieckTopology C') (e : C' ≌ X.C) [e.functor.IsContinuous J' X.J] :
    RingedSite.{u, v, w} where
  C := C'
  J := J'
  O := (e.functor.sheafPushforwardContinuous CommRingCat.{w} J' X.J).obj X.O

end AlgebraicGeometry.RingedSite

/-! ### The slice comparison of Stacks 04M0 is an equivalence of sites -/

namespace AlgebraicGeometry.Space.SmallEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The inverse of the slice comparison along an étale morphism of algebraic spaces is
cocontinuous for the localized small étale topologies: it is the functor of an equivalence whose
inverse, postcomposition itself, is cover preserving. -/
theorem isCocontinuous_postcompOverInverse (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS X.1) :
    (postcompOverEquivalence B S hS f hf V).inverse.IsCocontinuous
      ((topology B S hS Y.1).over ((smallEtalePostcomp B S hS f hf).obj V))
      ((topology B S hS X.1).over V) :=
  ((postcompOverEquivalence B S hS f hf V).symm.toAdjunction.isCocontinuous_iff_coverPreserving
    ((topology B S hS Y.1).over ((smallEtalePostcomp B S hS f hf).obj V))
    ((topology B S hS X.1).over V)).2 (coverPreserving_overPostcomp B S hS f hf V)

/-- **The slice comparison of Stacks 04M0 is an equivalence of sites.**  For an étale morphism
`f : X ⟶ Y` of algebraic spaces and an étale chart `V` of `X`, a sieve on the slice of the small
étale site of `Y` at the composite chart is covering exactly when its inverse image on the slice
of the small étale site of `X` at `V` is.

This is the hypothesis under which the reindexing results of this file apply to the small étale
site of an algebraic space; it follows from cocontinuity of the comparison in both directions,
which in turn is cover preservation in both directions. -/
instance isDenseSubsite_postcompOverInverse (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS X.1) :
    (postcompOverEquivalence B S hS f hf V).inverse.IsDenseSubsite
      ((topology B S hS Y.1).over ((smallEtalePostcomp B S hS f hf).obj V))
      ((topology B S hS X.1).over V) :=
  have _ := isCocontinuous_overPostcomp B S hS f hf V
  have _ := isCocontinuous_postcompOverInverse B S hS f hf V
  Equivalence.isDenseSubsite_inverse_of_isCocontinuous
    ((topology B S hS X.1).over V)
    ((topology B S hS Y.1).over ((smallEtalePostcomp B S hS f hf).obj V))
    (postcompOverEquivalence B S hS f hf V)

end AlgebraicGeometry.Space.SmallEtale

end
