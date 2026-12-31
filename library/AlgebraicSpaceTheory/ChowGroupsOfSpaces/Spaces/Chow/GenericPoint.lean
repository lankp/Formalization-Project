/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/Cycles.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.Decent.IntegralClosedSubspaces
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.WeilDivisor
public import Preliminaries.Topology.Dimension.Codimension

/-!
# The generic point of an integral closed subspace

An integral closed subspace of an algebraic space has a generic point.

## Main definitions

* `AlgebraicGeometry.Space.IntegralClosedSubspace.genericPoint`: the generic point of an integral
  closed subspace, as a point of the subspace.

## Main results

* `AlgebraicGeometry.Space.isGenericPoint_pointsMap_genericPoint`: its image is a generic point of
  the set of points of the subspace.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0ENF
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The space of points of an integral closed subspace is quasi-sober. -/
theorem IntegralClosedSubspace.quasiSober_points (Z : IntegralClosedSubspace B S hS X) :
    QuasiSober (points B S hS Z.subspace.toFunctor) :=
  quasiSober_points_of_isDecentSpace B S hS Z.isClosedSubspace.1 Z.isIntegralSpace.2.1

/-- The space of points of an integral closed subspace is irreducible. -/
theorem IntegralClosedSubspace.irreducibleSpace_points
    (Z : IntegralClosedSubspace B S hS X) :
    IrreducibleSpace (points B S hS Z.subspace.toFunctor) :=
  Z.isIntegralSpace.2.2

/-- The generic point of an integral closed subspace, as a point of the subspace. -/
noncomputable def IntegralClosedSubspace.genericPoint (Z : IntegralClosedSubspace B S hS X) :
    points B S hS Z.subspace.toFunctor :=
  letI := Z.quasiSober_points B S hS
  letI := Z.irreducibleSpace_points B S hS
  _root_.genericPoint (points B S hS Z.subspace.toFunctor)

/-- The closure of the generic point of an integral closed subspace is the whole space of points. -/
theorem IntegralClosedSubspace.closure_singleton_genericPoint
    (Z : IntegralClosedSubspace B S hS X) :
    closure ({Z.genericPoint B S hS} : Set (points B S hS Z.subspace.toFunctor)) = Set.univ :=
  let := Z.quasiSober_points B S hS
  let := Z.irreducibleSpace_points B S hS
  genericPoint_spec (points B S hS Z.subspace.toFunctor)

/-- The inclusion of an integral closed subspace is a closed embedding on points. -/
theorem IntegralClosedSubspace.isClosedEmbedding_pointsMap
    (hX : IsAlgebraicSpace B S hS X) (Z : IntegralClosedSubspace B S hS X) :
    Topology.IsClosedEmbedding
      (pointsMap B S hS Z.subspace.toFunctor Z.subspace.ι) :=
  ⟨isEmbedding_pointsMap_of_isImmersion B S hS hX Z.subspace.ι
      (isImmersion_of_isClosedImmersion B S hS Z.isClosedSubspace.2),
    isClosed_range_pointsMap_integralClosedSubspace B S hS hX Z⟩

/-- The inclusion of an integral closed subspace maps its generic point to a generic point of its
set of points. -/
theorem isGenericPoint_pointsMap_genericPoint (hX : IsAlgebraicSpace B S hS X)
    (Z : IntegralClosedSubspace B S hS X) :
    IsGenericPoint
      (pointsMap B S hS Z.subspace.toFunctor Z.subspace.ι (Z.genericPoint B S hS))
      (subspacePointSet B S hS X Z.subspace) := by
  have hι := Z.isClosedEmbedding_pointsMap B S hS hX
  have h := IsGenericPoint.image (Z.closure_singleton_genericPoint B S hS) hι.continuous
  rwa [Set.image_univ, hι.isClosed_range.closure_eq] at h

end AlgebraicGeometry.Space

end
