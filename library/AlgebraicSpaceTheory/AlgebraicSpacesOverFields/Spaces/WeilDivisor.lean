/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/WeilDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection

/-!
# Prime divisors and Weil divisors on an algebraic space

A *prime divisor* of an algebraic space `X` is an integral closed subspace `Z ⊆ X` of
codimension one, that is, one whose generic point is a point of codimension one of `X`. A
*Weil divisor* is a formal sum `D = ∑ n_Z Z` over prime divisors whose nonzero part has
locally finite support in `|X|`. These form a group `Div(X)` under coefficientwise addition.

## Main definitions

* `AlgebraicGeometry.Space.subspacePointSet` is the set of points of `X` underlying a
  subfunctor of `X`.
* `AlgebraicGeometry.Space.PrimeDivisor` is the type of prime divisors of `X`.
* `AlgebraicGeometry.Space.WeilDivisor` is the group of Weil divisors of `X`, as the additive
  subgroup of locally finitely supported integer coefficient families on prime divisors.

## Implementation notes

The point set underlying a subspace is the image of its points in the ambient space, and
codimension is `codimension` of Stacks 02I3 applied to the closure of the generic point for
the canonical topology `AlgebraicGeometry.Space.pointTopology` on `|X|`. The generic point of
a prime divisor is recorded existentially in the structure, so that a prime divisor does not
carry a choice of point as data; `AlgebraicGeometry.Space.PrimeDivisor.genericPoint` extracts
one when needed.

The source states the definitions for a locally Noetherian integral algebraic space, which is
the situation in which they are used; they are stated here for an arbitrary presheaf on the
big fppf site over `S`, the extra hypotheses being carried by the clients that need them.

Local finiteness is tested on the point sets of exactly the prime divisors with nonzero
coefficient, as in the source. Presenting the Weil divisors as an `AddSubgroup` of the
coefficient families gives the group structure of `Div(X)` with no further work.

## References

* [Stacks Project, Tag 0ENJ](https://stacks.math.columbia.edu/tag/0ENJ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The set of points of `X` underlying a subfunctor of `X`, that is, the image of the points
of the subfunctor under the inclusion. -/
abbrev subspacePointSet (Z : Subfunctor X) : Set (points B S hS X) :=
  Set.range (pointsMap B S hS Z.toFunctor Z.ι)

end AlgebraicGeometry.Space

end
