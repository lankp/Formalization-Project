/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ClosedPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Different.Support.EtaleDiscreteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber

/-!
# Closed points of a represented algebraic space

## Main results

* `AlgebraicGeometry.Space.isClosed_singleton_iff_isClosed_singleton_pointsToScheme`: a point of the
  algebraic space represented by a scheme is closed if and only if it is a closed point of the
  scheme.

## References

* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A point of the algebraic space represented by a scheme `U` is closed if and only if the
corresponding point of `U` is closed. -/
theorem isClosed_singleton_iff_isClosed_singleton_pointsToScheme
    (U : BigFppfOver B S hS) (a : points B S hS (yoneda.obj U)) :
    IsClosed ({a} : Set (points B S hS (yoneda.obj U))) ↔
      IsClosed ({pointsToScheme B S hS U a} :
        Set ((BigFppfOver.toScheme B S hS).obj U)) := by
  rw [← (schemePointsHomeomorph B S hS U).isClosed_image, Set.image_singleton,
    schemePointsHomeomorph_apply]

end AlgebraicGeometry.Space

end
