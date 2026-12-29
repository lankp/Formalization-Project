/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/EtalePullbackComponents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Chow.IntegralClosedSubspaceMaps
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import Mathlib.Topology.Irreducible
public import Preliminaries.Topology.Noetherian.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage

/-!
# Components of the étale inverse image of an integral closed subspace

In the situation of Stacks 0EDT let `X/B` and `Y/B` be good, let `f : X ⟶ Y` be an étale
morphism over the base and let `Z ⊆ Y` be an integral closed subspace. The inverse image
`f^{-1}(Z)` is then a closed subspace of `X`, and each irreducible component of its set of
points carries a reduced closed subspace structure which is integral; so the irreducible
components of `f^{-1}(Z)` are integral closed subspaces of `X`, as in Stacks 0EE8.

Each of them has the same δ-dimension as `Z`. This is where étaleness enters, twice: an étale
morphism is locally quasi-finite, so the dimension function of Situation 0EDT is unchanged
along it, and an étale morphism is open on points, which forces a generic point of a component
of `f^{-1}(Z)` to be carried to the generic point of `|Z|`. The second step also uses that the
irreducible components of a closed subset of `|X|` are locally finite, by Stacks 0EE5: that is
what produces an open neighbourhood of a generic point of one component meeting no other.

Local finiteness of the family of components is the last ingredient, and the four statements
together say that the formal sum of the irreducible components of `f^{-1}(Z)`, each with
coefficient one, is a well-defined element of the group `Z_{δ(Z)}(X)` of Stacks 0EDZ.

## Implementation notes

The cycle identity `f^*[Z] = ∑ [Z']` of Stacks 0EPY is not proved here: its left-hand side, the
flat pullback of Stacks 0EP8 applied to the cycle `[Z]` of Stacks 0EE9, lives in files that import
this one. The identity is
`IntegralClosedSubspace.flatPullbackMap_integralCycle_eq_preimageComponentsCycle` in
`StacksFrontier.AlgebraicGeometry.Spaces.Chow.EtalePullbackIdentity`. What is proved here is that
the right-hand side of the formula is a well-defined element of `Z_{δ(Z)}(X)`, which is the part
of the statement that does not presuppose the left-hand side.

The components are indexed as in Stacks 0EE5, by `irreducibleComponents` of the set of points
of the inverse image, rather than by the predicate
`AlgebraicGeometry.Space.IsIrreducibleComponent` of Stacks 0EE8. Indexing makes the family whose
local finiteness is at issue a family of sets over an index type, which is what `LocallyFinite`
and `AlgebraicGeometry.Space.locallyFinite_irreducibleComponents_of_isClosed` ask for, and it
produces the components as integral closed subspaces of `X` rather than of the inverse image,
which is how a cycle on `X` is indexed.

The set of points of the inverse image is taken to be the inverse image of the set of points,
and its agreement with the set of points of the closed subspace `f^{-1}(Z)` is
`AlgebraicGeometry.Space.subspacePointSet_preimage`. That subspace is
`CategoryTheory.Subfunctor.preimage`, so the agreement is the base-change computation
`AlgebraicGeometry.Space.preimage_image_pointsMap_of_isPullback` applied to the cartesian square
of Stacks 083Q, and no choice of a fibre product has to be made.

The step at which étaleness enters is isolated as a statement about a continuous open map
between topological spaces; only there is local finiteness of the components needed, and that
hypothesis cannot be dropped. The map from `{0} ∪ {1/n : n ≥ 1} ⊆ ℝ` to the Sierpiński space
sending `0` to the closed point and every `1/n` to the generic point is continuous and open, and
the whole of its source is the inverse image of the closure of the generic point; but `{0}` is an
irreducible component of that inverse image whose generic point is not carried to the generic
point.

The formal sum of the components is recorded as a coefficient family, with membership in the
subgroup `AlgebraicGeometry.Space.cyclesOfDimension` as a separate statement; this keeps the
definition independent of the δ-dimension of the subspace.

## References

* [Stacks Project, Tag 0EPY](https://stacks.math.columbia.edu/tag/0EPY)
* [Stacks Project, Tag 0EDT](https://stacks.math.columbia.edu/tag/0EDT)
* [Stacks Project, Tag 0EDX](https://stacks.math.columbia.edu/tag/0EDX)
* [Stacks Project, Tag 0EDZ](https://stacks.math.columbia.edu/tag/0EDZ)
* [Stacks Project, Tag 0EE5](https://stacks.math.columbia.edu/tag/0EE5)
* [Stacks Project, Tag 0EE8](https://stacks.math.columbia.edu/tag/0EE8)
* [Stacks Project, Tag 083Q](https://stacks.math.columbia.edu/tag/083Q)
* [Stacks Project, Tag 03IR](https://stacks.math.columbia.edu/tag/03IR)
* [Stacks Project, Tag 03XU](https://stacks.math.columbia.edu/tag/03XU)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### The inverse image of an integral closed subspace -/

section Preimage

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The set of points of the inverse image of a subfunctor is the inverse image of its set of
points: the inverse image is a leg of a cartesian square over the subfunctor by Stacks 083Q, and
the set of points of a leg of a cartesian square is the inverse image of the set of points of
the opposite leg. -/
theorem subspacePointSet_preimage (f : X ⟶ Y) (Z : Subfunctor Y) :
    subspacePointSet B S hS X (Z.preimage f) =
      pointsMap B S hS X f ⁻¹' subspacePointSet B S hS Y Z := by
  simpa using (preimage_image_pointsMap_of_isPullback B S hS
    (Subfunctor.isPullback_preimage f Z) Set.univ).symm

end Preimage

end AlgebraicGeometry.Space

end
