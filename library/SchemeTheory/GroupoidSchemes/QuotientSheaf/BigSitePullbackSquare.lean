/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/QuotientSheaf/BigSitePullbackSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.PullbackSquare
public import SchemeTheory.TopologiesOnSchemes.BigSites.AbelianSheaves
public import SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites

/-!
# Cartesian squares of quotient sheaves on subcanonical sites

Let `j : R ⟶ U ×_S U` and `j' : R' ⟶ U' ×_S U'` be equivalence relations over `S` and let
`(r, f)` be a morphism from `j` to `j'` whose square on source maps is cartesian. Then `U` is
the fibre product of `U'` and `U/R` over `U'/R'` as sheaves for every subcanonical topology, so
for the Zariski, étale, smooth, syntomic and fppf topologies.

## Main results

* `DCAG.Groupoids.isPullback_toQuotientSheaf_of_subcanonical`: the statement above.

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
objects of the site. -/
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
