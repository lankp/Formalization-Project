/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/EquivalenceRelationQuasiFiniteRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.GroupoidRestriction
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionEquivalenceRelation
public import SchemeTheory.MoreOnGroupoidSchemes.GroupoidInverse
public import SchemeTheory.MoreOnGroupoidSchemes.OverPullback
public import SchemeTheory.MoreOnGroupoidSchemes.RestrictionProperties
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Defs
public import SchemeTheory.Schemes.Points.FieldValued

/-!
# Locally quasi-finite refinements of a groupoid scheme

Let `(U, R, s, t, c)` be a groupoid scheme.  A refinement is a morphism `g : U' ⟶ U` whose
*reach map* `U' ×_{g, U, t} R ⟶ U`, which sends an arrow to its source, is a flat covering that is
locally of finite presentation and locally quasi-finite.

## Main definitions

* `DCAG.Groupoids.GroupoidScheme.QuasiFiniteRefinement`: such a morphism `g`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0489
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.GroupoidScheme

universe u v w

namespace DCAG.Groupoids.GroupoidScheme

variable {S : Scheme.{u}} {C : Type v} [Category.{w} C]

/-- A morphism `g : U' ⟶ U` to the objects of a groupoid scheme whose reach map
`U' ×_{g, U, t} R ⟶ U`, which sends an arrow to its source, is flat, locally of finite presentation
and locally quasi-finite, and a covering of the site.  See [Stacks, Tag 0489]. -/
structure QuasiFiniteRefinement (J : GrothendieckTopology C) (F : C ⥤ Over S)
    (G : GroupoidScheme S) where
  /-- The scheme `U'`. -/
  objects : Over S
  /-- The morphism `g : U' ⟶ U`. -/
  projection : objects ⟶ G.objects
  /-- The reach map is flat. -/
  reach_flat : Flat (restrictionReachMap G projection).left
  /-- The reach map is locally of finite presentation. -/
  reach_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (restrictionReachMap G projection).left
  /-- The reach map is locally quasi-finite. -/
  reach_locallyQuasiFinite : LocallyQuasiFinite (restrictionReachMap G projection).left
  /-- The object of the site for the source of the reach map. -/
  siteSource : C
  /-- The object of the site for `U`. -/
  siteTarget : C
  /-- `siteSource` is the source of the reach map. -/
  siteSourceIso : F.obj siteSource ≅ pullback projection G.target
  /-- `siteTarget` is `U`. -/
  siteTargetIso : F.obj siteTarget ≅ G.objects
  /-- The reach map as a morphism of the site. -/
  cover : siteSource ⟶ siteTarget
  /-- `cover` is the reach map. -/
  cover_spec : F.map cover ≫ siteTargetIso.hom =
    siteSourceIso.hom ≫ restrictionReachMap G projection
  /-- `cover` generates a covering sieve. -/
  cover_mem : Sieve.generate (Presieve.singleton cover) ∈ J siteTarget

end DCAG.Groupoids.GroupoidScheme

end
