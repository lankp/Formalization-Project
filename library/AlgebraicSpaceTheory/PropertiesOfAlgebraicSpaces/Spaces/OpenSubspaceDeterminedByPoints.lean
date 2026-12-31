/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenFiltrationSeparatedNeighbourhoods.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence

/-!
# An open subspace is determined by its points

An open subspace of an algebraic space `X` is the open subspace of `X` with the same points (Stacks
03BZ).

## Main results

* `AlgebraicGeometry.Space.eq_openSubspaceOfPoints_range_pointsMap`

## References

* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An open subspace of an algebraic space is the open subspace given by its set of points. -/
theorem eq_openSubspaceOfPoints_range_pointsMap
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (G : Subfunctor X) (hG : IsOpenSubspace B S hS G) :
    G = openSubspaceOfPoints B S hS X (Set.range (pointsMap B S hS G.toFunctor G.ι)) := by
  have hcut := isOpenSubspace_openSubspaceOfPoints B S hS hX _
    (isOpen_range_pointsMap_of_isOpenImmersion B S hS G.ι hG.2)
  have hrange := range_pointsMap_ι_openSubspaceOfPoints B S hS (F := X)
    (Set.range (pointsMap B S hS G.toFunctor G.ι))
  exact le_antisymm (le_of_range_pointsMap_ι_subset B S hS hcut hrange.ge)
    (le_of_range_pointsMap_ι_subset B S hS hG hrange.le)

end AlgebraicGeometry.Space
