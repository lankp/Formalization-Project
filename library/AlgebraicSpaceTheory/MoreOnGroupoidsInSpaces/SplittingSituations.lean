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
# The quasi-splitting situation of a groupoid scheme

A *quasi-splitting situation* is a groupoid scheme `(U, R, s, t, c)` with a point `u` of `U` such
that `s` and `t` are separated and locally of finite type and `s` is quasi-finite at the identity
arrow of `u`. Under these hypotheses the groupoid is quasi-split on an étale neighbourhood of `u`.

## Main definitions

* `AlgebraicGeometry.Space.QuasiSplittingSituation` bundles the quasi-splitting hypotheses.

## Implementation notes

The structural maps of a `DCAG.Groupoids.GroupoidScheme` are morphisms in a category of schemes over
the base, so the geometric hypotheses are imposed on their underlying scheme morphisms.
Quasi-finiteness at a point is `AlgebraicGeometry.quasiFiniteAt`, which already includes the local
finite-type condition at that point. The separatedness and local finite-type hypotheses are
instance-implicit fields and are registered as instances, so they are found by typeclass synthesis
once such a situation is destructured.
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
