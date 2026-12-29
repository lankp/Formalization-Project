/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/QuotientSheaf/BigSitePullbackSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.PullbackSquare
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import SchemeTheory.TopologiesOnSchemes.BigSites.AbelianSheaves
public import SchemeTheory.TopologiesOnSchemes.BigSites.StandardCoveringSieves
public import SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiPrecoverage
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies

/-!
# Cartesian squares of quotient sheaves on the five big sites

Let `j : R ⟶ U ×_S U` and `j' : R' ⟶ U' ×_S U'` be equivalence relations over `S` and let
`(r, f)` be a morphism from `j` to `j'` whose square on source maps is cartesian. Then `U` is
the fibre product of `U'` and `U/R` over `U'/R'` as sheaves for each of the Zariski, étale,
smooth, syntomic and fppf topologies.

`DCAG.Groupoids.isPullback_toQuotientSheaf` proves this for an arbitrary topology on an
arbitrary presenting site, but only under the hypothesis that the restricted functors of
points of `U` and of `U'` are sheaves. On a subcanonical site that hypothesis is a theorem as
soon as `U` and `U'` come from objects of the site, because the restricted functor of points
of the scheme presented by an object is then the presheaf represented by that object. Each of
the five big sites of `AlgebraicGeometry.BigSite` is subcanonical, so the hypothesis is
discharged there and the five instances of the source statement are unconditional.

## Main results

* `DCAG.Groupoids.isPullback_toQuotientSheaf_of_subcanonical` discharges the two sheaf
  hypotheses of `DCAG.Groupoids.isPullback_toQuotientSheaf` over any subcanonical topology
  on a site presented by a fully faithful functor.
* `AlgebraicGeometry.isPullback_toQuotientSheaf_overTopology` is the resulting statement on
  the localization at `S` of a big site of any of the five topologies.

## Implementation notes

The five topologies are handled in one declaration rather than five, by quantifying over
`AlgebraicGeometry.CoveringTopology`: `AlgebraicGeometry.BigSite` dispatches on it to the five
big-site structures and `AlgebraicGeometry.overTopology` to the five localized topologies, so
the quantified statement is exactly the "for each `τ`" of the source.

The scheme of relations `R` is an arbitrary scheme over `S`, not required to be an object of
the site: only the functors of points of `U` and of `U'` enter the square, so only those two
need the sheaf condition.

## References

* [Stacks Project, Tag 07S3](https://stacks.math.columbia.edu/tag/07S3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace DCAG.Groupoids

variable {S : Scheme.{u}} {C : Type v} [Category.{u} C]

/-- A cartesian square on the source maps of two equivalence relations induces a cartesian
square on their quotient sheaves, for a subcanonical topology on a site of `S`-schemes
presented by a fully faithful functor and for relations on the schemes presented by two
objects of the site.

This is `DCAG.Groupoids.isPullback_toQuotientSheaf` with its two sheaf hypotheses
discharged: on a subcanonical site the restricted functor of points of the scheme presented
by an object of the site is the presheaf represented by that object, which is a sheaf. -/
theorem isPullback_toQuotientSheaf_of_subcanonical (J : GrothendieckTopology C)
    [HasSheafify J (Type u)] [J.Subcanonical] (F : C ⥤ Over S) [F.Full] [F.Faithful]
    {R R' : Over S} {X X' : C} (j : PreRelation R (F.obj X)) (j' : PreRelation R' (F.obj X'))
    [IsEquivalenceRelation j.target j.source] [IsEquivalenceRelation j'.target j'.source]
    (r : R ⟶ R') (f : F.obj X ⟶ F.obj X')
    (hs : r ≫ j'.source = j.source ≫ f) (ht : r ≫ j'.target = j.target ≫ f)
    (hcart : IsPullback r j.source j'.source f) :
    IsPullback (toQuotientSheaf J F j) (F.op.whiskerLeft (yoneda.map f))
      (quotientSheafMap J F j j' r f hs ht).hom (toQuotientSheaf J F j') :=
  isPullback_toQuotientSheaf J F j j' r f hs ht hcart
    (isSheaf_points_obj J F X) (isSheaf_points_obj J F X')

end DCAG.Groupoids

namespace AlgebraicGeometry

open DCAG.Groupoids

/-- Set-valued presheaves on the localization at `S` of a big site can be sheafified: the
underlying category of a big site is essentially small, and so is its slice. -/
instance hasSheafify_overTopology_type (τ : CoveringTopology) (B : BigSite.{u} τ)
    (S : Scheme.{u}) (hS : S.size < cutoff τ B) :
    HasSheafify (overTopology τ B S hS) (Type u) :=
  hasSheafifyEssentiallySmallSite.{u, u, u + 1, u + 1, u} _ _

end AlgebraicGeometry

end
