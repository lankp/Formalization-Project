/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/Cycles.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.Germ.TranscendenceDegreeFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeChart
public import Preliminaries.Topology.Dimension.Catenary
public import Preliminaries.Topology.Dimension.DimensionFunctionCatenary
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import Preliminaries.Topology.Dimension.DimensionFunction
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.Decent.IntegralClosedSubspaces
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Sober
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeAdditivity
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.WeilDivisor

/-!
# Cycles on a good algebraic space

In the situation of Stacks 0EDT, let `X/B` be good. A *cycle* on `X` is a formal sum
`α = ∑ n_Z [Z]` over the integral closed subspaces `Z ⊆ X`, with integer coefficients, subject
to the condition that the point sets of the subspaces occurring with a nonzero coefficient form
a locally finite collection of subsets of `|X|`. A cycle is a *`k`-cycle* when every subspace
occurring with a nonzero coefficient has δ-dimension `k`, and the `k`-cycles form an abelian
group `Z_k(X)` under coefficientwise addition.

The δ-dimension of an integral closed subspace `Z ⊆ X` is the value of `δ_{X/B}` at the generic
point of `|Z|`. It is read off inside `Z` itself: an integral algebraic space is irreducible and
decent, hence its point space is irreducible and quasi-sober, so it has a generic point with no
hypothesis on the ambient space, and the inclusion carries that point to a generic point of
`|Z|`.

## Main definitions

* `AlgebraicGeometry.Space.IntegralClosedSubspace.genericPoint`: the generic point of an
  integral closed subspace, as a point of that subspace.

## Main results

* `AlgebraicGeometry.Space.isGenericPoint_pointsMap_genericPoint`: the inclusion carries the
  generic point of an integral closed subspace to a generic point of its point set.

## Implementation notes

Cycles are indexed by the integral closed subspaces themselves,
`AlgebraicGeometry.Space.IntegralClosedSubspace` of Stacks 0ENF, rather than by their generic
points. This is the shape of Stacks 0EDZ, and it is the shape of the existing
`AlgebraicGeometry.Space.WeilDivisor` of Stacks 0ENJ, whose point set abbreviation
`AlgebraicGeometry.Space.subspacePointSet` and whose local-finiteness clause are reused here.
Indexing by points would need the bijection of Stacks 0ENF between points and integral closed
subspaces, which is available only for a decent algebraic space; the formulation below needs no
decency hypothesis on `X`.

Local finiteness is tested, as in the source, on the point sets of exactly the subspaces with
nonzero coefficient; `AlgebraicGeometry.Space.cyclesOfDimension` is an `AddSubgroup` of the
coefficient families, so `Z_k(X)` inherits the group structure with no further work.

The δ-dimension needs no goodness hypothesis: `AlgebraicGeometry.Space.inducedDimensionValue`
is defined for an arbitrary morphism and an arbitrary function on the points of its target.
Goodness enters only where the value of the induced function has to be *computed*, through
`AlgebraicGeometry.Space.inducedDimensionValue_eq`, which is how
`AlgebraicGeometry.Space.inducedDimensionValue_comp_of_isLocallyQuasiFinite` is proved: the
relative transcendence degree is finite for a morphism locally of finite type, and Stacks 06RX
identifies it before and after a locally quasi-finite morphism.

## References

* [Stacks Project, Tag 0EDN](https://stacks.math.columbia.edu/tag/0EDN)
* [Stacks Project, Tag 0EDT](https://stacks.math.columbia.edu/tag/0EDT)
* [Stacks Project, Tag 0EDX](https://stacks.math.columbia.edu/tag/0EDX)
* [Stacks Project, Tag 0EDZ](https://stacks.math.columbia.edu/tag/0EDZ)
* [Stacks Project, Tag 06RX](https://stacks.math.columbia.edu/tag/06RX)
* [Stacks Project, Tag 0ENF](https://stacks.math.columbia.edu/tag/0ENF)
* [Stacks Project, Tag 0BDS](https://stacks.math.columbia.edu/tag/0BDS)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### The generic point of an integral closed subspace -/

section GenericPoint

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The point space of an integral closed subspace is quasi-sober: an integral algebraic space
is decent, and the point space of a decent algebraic space is quasi-sober. -/
theorem IntegralClosedSubspace.quasiSober_points (Z : IntegralClosedSubspace B S hS X) :
    QuasiSober (points B S hS Z.subspace.toFunctor) :=
  quasiSober_points_of_isDecentSpace B S hS Z.isClosedSubspace.1 Z.isIntegralSpace.2.1

/-- The point space of an integral closed subspace is irreducible, this being part of
integrality. -/
theorem IntegralClosedSubspace.irreducibleSpace_points
    (Z : IntegralClosedSubspace B S hS X) :
    IrreducibleSpace (points B S hS Z.subspace.toFunctor) :=
  Z.isIntegralSpace.2.2

/-- The *generic point* of an integral closed subspace `Z`, as a point of `Z`: the point space
of `Z` is irreducible and quasi-sober, so it has a generic point. -/
noncomputable def IntegralClosedSubspace.genericPoint (Z : IntegralClosedSubspace B S hS X) :
    points B S hS Z.subspace.toFunctor :=
  letI := Z.quasiSober_points B S hS
  letI := Z.irreducibleSpace_points B S hS
  _root_.genericPoint (points B S hS Z.subspace.toFunctor)

/-- The point space of an integral closed subspace is the closure of its generic point. -/
theorem IntegralClosedSubspace.closure_singleton_genericPoint
    (Z : IntegralClosedSubspace B S hS X) :
    closure ({Z.genericPoint B S hS} : Set (points B S hS Z.subspace.toFunctor)) = Set.univ :=
  let := Z.quasiSober_points B S hS
  let := Z.irreducibleSpace_points B S hS
  genericPoint_spec (points B S hS Z.subspace.toFunctor)

/-- The inclusion of an integral closed subspace is a closed embedding on points: it is an
embedding by Stacks 0ABJ, a closed immersion being an immersion, and its image is closed by
Stacks 04CD. -/
theorem IntegralClosedSubspace.isClosedEmbedding_pointsMap
    (hX : IsAlgebraicSpace B S hS X) (Z : IntegralClosedSubspace B S hS X) :
    Topology.IsClosedEmbedding
      (pointsMap B S hS Z.subspace.toFunctor Z.subspace.ι) :=
  ⟨isEmbedding_pointsMap_of_isImmersion B S hS hX Z.subspace.ι
      (isImmersion_of_isClosedImmersion B S hS Z.isClosedSubspace.2),
    isClosed_range_pointsMap_integralClosedSubspace B S hS hX Z⟩

/-- The image under the inclusion of the closure of a point of an integral closed subspace is
the closure of its image. -/
private theorem image_closure_singleton_pointsMap
    (hX : IsAlgebraicSpace B S hS X) (Z : IntegralClosedSubspace B S hS X)
    (y : points B S hS Z.subspace.toFunctor) :
    (pointsMap B S hS Z.subspace.toFunctor Z.subspace.ι) '' closure {y} =
      closure {pointsMap B S hS Z.subspace.toFunctor Z.subspace.ι y} := by
  rw [← (Z.isClosedEmbedding_pointsMap B S hS hX).closure_image_eq, Set.image_singleton]

/-- The inclusion of an integral closed subspace carries its generic point to a generic point
of its set of points: the inclusion is a closed embedding on points, so it commutes with
closures. -/
theorem isGenericPoint_pointsMap_genericPoint (hX : IsAlgebraicSpace B S hS X)
    (Z : IntegralClosedSubspace B S hS X) :
    IsGenericPoint
      (pointsMap B S hS Z.subspace.toFunctor Z.subspace.ι (Z.genericPoint B S hS))
      (subspacePointSet B S hS X Z.subspace) := by
  have h := image_closure_singleton_pointsMap B S hS hX Z (Z.genericPoint B S hS)
  rw [Z.closure_singleton_genericPoint B S hS, Set.image_univ] at h
  exact h.symm

end GenericPoint

end AlgebraicGeometry.Space

end
