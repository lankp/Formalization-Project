/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/SplittingSituations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.Basic
public import SchemeTheory.GroupoidSchemes.Stabilizer.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Defs

/-!
# Standing hypotheses for the étale localization of a groupoid scheme

Étale localization of a groupoid scheme at a point of its object scheme proceeds under one
of three standing sets of hypotheses.  In all three the source and target of the groupoid
are separated and locally of finite type; they differ in what is required of the
stabilizer of the chosen point and of the source map along it.  The *quasi-splitting*
hypotheses ask only that the source be quasi-finite at the identity arrow of the point; the
*strong splitting* hypotheses ask that the set of arrows from the point to itself be finite
and that the source be quasi-finite at each of them; the *splitting* hypotheses ask the
same of the scheme-theoretic stabilizer.

## Main definitions

* `AlgebraicGeometry.Space.QuasiSplittingSituation` bundles the quasi-splitting hypotheses.

## Implementation notes

The structural maps of a `DCAG.Groupoids.GroupoidScheme` are morphisms in a category of
schemes over the base, so the geometric hypotheses are imposed on their underlying scheme
morphisms.  Quasi-finiteness at a point is `AlgebraicGeometry.quasiFiniteAt`, which already
includes the local finite-type condition at that point.  The separatedness and local
finite-type hypotheses are instance-implicit fields and are registered as instances, so
they are found by typeclass synthesis once such a situation is destructured.

The three situations record the stabilizer in the two inequivalent ways the source uses.
`AlgebraicGeometry.Space.StrongSplittingSituation` uses the set of points of the arrow
scheme whose source and target are both the chosen point, while
`AlgebraicGeometry.Space.SplittingSituation` uses the fibre over the chosen point of the
stabilizer group scheme `AlgebraicGeometry.stabilizer`, whose points are recorded through
its structure map and transported to arrows by `AlgebraicGeometry.stabilizerArrow`.

## References

* [Stacks Project, Tag 04RL](https://stacks.math.columbia.edu/tag/04RL)
* [Stacks Project, Tag 04RV](https://stacks.math.columbia.edu/tag/04RV)
* [Stacks Project, Tag 0DTB](https://stacks.math.columbia.edu/tag/0DTB)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory DCAG.Groupoids

universe u

namespace AlgebraicGeometry.Space

/-- **Stacks Project, Tag 04RV.** The standing quasi-splitting situation: a point `u` of
the object scheme of a groupoid scheme whose source and target are separated and locally of
finite type, with the source quasi-finite at the identity arrow `e(u)`. -/
@[stacks 04RV]
structure QuasiSplittingSituation where
  /-- The base scheme. -/
  S : Scheme.{u}
  /-- The groupoid scheme `(U, R, s, t, c, e, i)` over `S`. -/
  groupoid : GroupoidScheme S
  /-- The chosen point `u` of the object scheme `U`. -/
  u : groupoid.objects.left
  /-- The source map `s : R ⟶ U` is separated. -/
  [sourceSeparated : IsSeparated groupoid.source.left]
  /-- The target map `t : R ⟶ U` is separated. -/
  [targetSeparated : IsSeparated groupoid.target.left]
  /-- The source map `s : R ⟶ U` is locally of finite type. -/
  [sourceLocallyOfFiniteType : LocallyOfFiniteType groupoid.source.left]
  /-- The target map `t : R ⟶ U` is locally of finite type. -/
  [targetLocallyOfFiniteType : LocallyOfFiniteType groupoid.target.left]
  /-- The source map is quasi-finite at the identity arrow `e(u)`. -/
  sourceQuasiFiniteAtIdentity :
    quasiFiniteAt groupoid.source.left (groupoid.identity.left u)

attribute [instance] QuasiSplittingSituation.sourceSeparated
  QuasiSplittingSituation.targetSeparated
  QuasiSplittingSituation.sourceLocallyOfFiniteType
  QuasiSplittingSituation.targetLocallyOfFiniteType

end AlgebraicGeometry.Space

end
