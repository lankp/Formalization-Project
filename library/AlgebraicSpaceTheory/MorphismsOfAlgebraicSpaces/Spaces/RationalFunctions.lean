/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RationalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Sober.Defs

/-!
# Dense open subspaces

An open subspace of an algebraic space is dense if its points are dense.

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

/-- An open subspace of `X` whose points are dense in the points of `X`. -/
abbrev IsDenseOpenSubspace (_hX : IsAlgebraicSpace B S hS X) (U : Subfunctor X) : Prop :=
  IsOpenSubspace B S hS U ∧ Dense (Set.range (pointsMap B S hS U.toFunctor U.ι))

end AlgebraicGeometry.Space

end
