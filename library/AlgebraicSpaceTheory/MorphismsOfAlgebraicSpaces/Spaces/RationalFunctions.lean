/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RationalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Preliminaries.Tags.StacksAttribute

/-!
# Rational maps of algebraic spaces and the ring of rational functions

A rational map between algebraic spaces over a scheme is an equivalence class of morphisms
defined on dense open subspaces. Two representatives are equivalent if their restrictions
agree on a common dense open subspace. Relative to maps to a third algebraic space, a
rational map is over that space if it has a representative over it. A rational *function* is
a rational map to the relative affine line, and the pointwise operations on representatives
make the rational functions a commutative ring.

## Main definitions

* `AlgebraicGeometry.Space.IsDenseOpenSubspace` is an open subspace whose point set is dense.

## Implementation notes

A subspace is a subfunctor. Its underlying point set is the range of the map on field-valued
point classes induced by its inclusion, and density refers to
`AlgebraicGeometry.Space.pointTopology`, the topology of Tag 03BX on the point set of Tag
03BU, installed here as a local instance. Thus the chosen big fppf site is explicit, as in
the preceding algebraic-space material. The quotient and its class map are exposed to
clients through the usual quotient API; the relative predicate asks for one representative
commuting with the two maps to the base.

The algebraicity hypothesis `hX` is a parameter of `IsDenseOpenSubspace` even though
`AlgebraicGeometry.Space.pointTopology` needs no such hypothesis, so that the predicate, the
structure of partial maps and the type of rational maps are indexed exactly as in the source
definition; it is named `_hX` where it is unused. It is *used* in the proof that two dense
open subspaces contain a common one: that is where the open subspace cut out by an open set
of points, Tag 03BZ, enters.

Transitivity is the only non-formal clause of part (1) of Tag 0EMM. The common dense open
subspace of two dense open subspaces is the one cut out by the intersection of their point
sets, which is open because the point set of an open subspace is open, and dense because the
intersection of a dense open set with a dense set is dense. Note that no irreducibility or
integrality hypothesis is needed for this, even though the source introduces rational
functions only for integral algebraic spaces: the intersection of two dense *open* sets is
dense in an arbitrary topological space. The same two facts — a common refinement, and `⊤`
as a dense open subspace — are what make the dense open subspaces a nonempty directed system
under reverse inclusion, which is how the ring structure is built.

The ring of rational functions is obtained as a direct limit, not by defining the operations
on the quotient by hand. Three private constructions carry that out, and none of them is
part of the interface of this file:

* `sectionsRing Z` is the ring of *natural families of global sections* on a presheaf `Z`:
  families assigning to a section of `Z` over an object of the site a global section of the
  underlying scheme, compatibly with restriction. It is a subring of a product of rings, so
  its commutative-ring structure is free, and `sectionsEquiv` identifies it with the
  morphisms `Z ⟶ affineLineFunctor` through `affineLineCoordinate`. The alternative — a
  commutative-ring instance on the type `Z ⟶ affineLineFunctor` itself — was rejected
  because such an instance is keyed on `Quiver.Hom` and would be attempted on every
  morphism of presheaves.
* `DenseOpen` is the dense open subspaces ordered by reverse inclusion. It is a bespoke
  structure with its own `Preorder` instance rather than `OrderDual` of a subtype of
  `Subfunctor X`, because the proof terms of the source definition — a containment of
  subfunctors — are then *syntactically* the `≤` of the index, and the projection to the
  underlying subfunctor reduces by iota on a constructor. With `OrderDual` both go through
  `Equiv` coercions which block `rw` and elaboration.
* `toDenseOpenLimit` is the resulting bijection with `Ring.DirectLimit`, along which the
  ring structure is transported by `Equiv.commRing`. Mathlib's other direct limit,
  `_root_.DirectLimit`, is literally a quotient of a sigma type by the relation of Tag 0EMM
  and would give the bijection for free, but its algebraic instances are stated through
  `FunLike`/hom-class instance arguments whose resolution needs a raised
  `maxSynthPendingDepth`, so `Ring.DirectLimit` is used instead and the bijection is proved
  by hand from `Ring.DirectLimit.exists_of` and `Ring.DirectLimit.of.zero_exact`.

Mathlib has the same notions for schemes, as `AlgebraicGeometry.Scheme.PartialMap` and
`AlgebraicGeometry.Scheme.RationalMap`; the declarations here are the algebraic-space
versions and live in the `AlgebraicGeometry.Space` namespace, so no name is shadowed.

## References

* [Stacks Project, Tag 0EMM](https://stacks.math.columbia.edu/tag/0EMM)
* [Stacks Project, Tag 0EMP](https://stacks.math.columbia.edu/tag/0EMP)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
-/

@[expose] public section

open CategoryTheory

universe w v' v u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- An open subspace whose underlying point set is dense in the source. -/
abbrev IsDenseOpenSubspace (_hX : IsAlgebraicSpace B S hS X) (U : Subfunctor X) : Prop :=
  IsOpenSubspace B S hS U ∧ Dense (Set.range (pointsMap B S hS U.toFunctor U.ι))

end AlgebraicGeometry.Space

end
