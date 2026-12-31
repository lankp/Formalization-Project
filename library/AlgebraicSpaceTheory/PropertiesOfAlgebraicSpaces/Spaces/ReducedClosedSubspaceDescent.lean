/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ReducedClosedSubspaceDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace

/-!
# The inclusion of a reduced closed subspace

The inclusion of the reduced closed subspace of an algebraic space on a closed set of points is a
closed immersion.

## Main results

* `AlgebraicGeometry.Space.isClosedImmersion_ι_reducedClosedSubspace`: the inclusion is a closed
  immersion.

## References

* [Stacks Project, Tag 03IQ](https://stacks.math.columbia.edu/tag/03IQ)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The inclusion of the reduced closed subspace on a closed set of points is a closed immersion. -/
theorem isClosedImmersion_ι_reducedClosedSubspace (hX : IsAlgebraicSpace B S hS X)
    (T : Set (points B S hS X)) (hT : _root_.IsClosed T) :
    IsClosedImmersion B S hS (reducedClosedSubspace B S hS X hX T hT).ι :=
  (isClosedSubspace_reducedClosedSubspace B S hS X hX T hT).2

end AlgebraicGeometry.Space

end
