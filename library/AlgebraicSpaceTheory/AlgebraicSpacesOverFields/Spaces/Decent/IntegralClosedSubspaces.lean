/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/IntegralClosedSubspaces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.CodimensionZeroCriterion
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Sober
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Sober
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.SpecializingSurjection

/-!
# Points, irreducible closed subsets and integral closed subspaces

Let `X` be a decent algebraic space over a scheme `S`. There are canonical bijections between

1. the points of `X`, that is `|X|`;
2. the irreducible closed subsets of `|X|`;
3. the integral closed subspaces of `X`,

the bijection from (1) to (2) sending a point to the closure of that point and the bijection
from (3) to (2) sending a closed subspace to its set of points. This is **Stacks 0ENF**.

Both bijections are stated as bijectivity of an explicitly given map rather than as the
existence of an abstract equivalence, because *which* map it is belongs to the statement.

The map from (1) to (2) is `TopologicalSpace.IrreducibleCloseds.closureSingleton`.

## Main definitions

* `AlgebraicGeometry.Space.IntegralClosedSubspace`: the integral closed subspaces of an
  algebraic space, that is (3).

## Implementation notes

The bijection from (1) to (2) is soberness of `|X|`, Stacks 03K6: injectivity is the Kolmogorov
property `AlgebraicGeometry.Space.t0Space_points_of_isDecentSpace`, which is Stacks 03K3, and
surjectivity is quasi-soberness `AlgebraicGeometry.Space.quasiSober_points_of_isDecentSpace`,
which goes through Stacks 086U.

Surjectivity of the map from (3) to (2) uses the reduced induced closed subspace structure of
Stacks 047X on an irreducible closed set of points, which is the subspace of Stacks 03IQ. The
existence clause of Stacks 03IQ uses Stacks 02W8 at the closed immersions,
`AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_isClosedImmersion`; injectivity
uses only the uniqueness clause.

The map from (1) to (2) is `TopologicalSpace.IrreducibleCloseds.closureSingleton` rather than the
inverse of Mathlib's `irreducibleSetEquivPoints`, which requires `QuasiSober` and `T0Space`
instances that the injectivity statement does not assume.

The topology on points is the local instance `AlgebraicGeometry.Space.pointTopology`.

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 03IQ](https://stacks.math.columbia.edu/tag/03IQ)
* [Stacks Project, Tag 03K3](https://stacks.math.columbia.edu/tag/03K3)
* [Stacks Project, Tag 03K6](https://stacks.math.columbia.edu/tag/03K6)
* [Stacks Project, Tag 03KF](https://stacks.math.columbia.edu/tag/03KF)
* [Stacks Project, Tag 047X](https://stacks.math.columbia.edu/tag/047X)
* [Stacks Project, Tag 04CD](https://stacks.math.columbia.edu/tag/04CD)
* [Stacks Project, Tag 0ABJ](https://stacks.math.columbia.edu/tag/0ABJ)
* [Stacks Project, Tag 0AD4](https://stacks.math.columbia.edu/tag/0AD4)
* [Stacks Project, Tag 0ENF](https://stacks.math.columbia.edu/tag/0ENF)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Integral closed subspaces -/

/-- An *integral closed subspace* of an algebraic space `X` over `S` is a closed subspace of
`X`, in the sense of Stacks 02YU, which is an integral algebraic space over `S`, in the sense of
Stacks 0AD4. -/
@[ext, stacks 0ENF "(3): the integral closed subspaces of an algebraic space"]
structure IntegralClosedSubspace (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) where
  /-- The underlying subfunctor of `X`. -/
  subspace : Subfunctor X
  /-- It is a closed subspace of `X`. -/
  isClosedSubspace : IsClosedSubspace B S hS subspace
  /-- It is an integral algebraic space over `S`. -/
  isIntegralSpace : IsIntegralSpace B S hS subspace.toFunctor

/-- The set of points of an integral closed subspace of `X` is closed in `|X|`. -/
theorem isClosed_range_pointsMap_integralClosedSubspace (hX : IsAlgebraicSpace B S hS X)
    (Z : IntegralClosedSubspace B S hS X) :
    IsClosed (Set.range (pointsMap B S hS Z.subspace.toFunctor Z.subspace.ι)) :=
  (isClosedImmersion_iff_isClosed_range_pointsMap B S hS hX Z.subspace.ι
    (isImmersion_of_isClosedImmersion B S hS Z.isClosedSubspace.2)).1 Z.isClosedSubspace.2

/-- The set of points of an integral closed subspace of `X` is irreducible in `|X|`. -/
theorem isIrreducible_range_pointsMap_integralClosedSubspace
    (Z : IntegralClosedSubspace B S hS X) :
    IsIrreducible (Set.range (pointsMap B S hS Z.subspace.toFunctor Z.subspace.ι)) := by
  have : IrreducibleSpace (points B S hS Z.subspace.toFunctor) := Z.isIntegralSpace.2.2
  have h := (IrreducibleSpace.isIrreducible_univ
      (points B S hS Z.subspace.toFunctor)).image
    (pointsMap B S hS Z.subspace.toFunctor Z.subspace.ι)
    (continuous_pointsMap B S hS Z.subspace.ι).continuousOn
  rwa [Set.image_univ] at h

end AlgebraicGeometry.Space

end
