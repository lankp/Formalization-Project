/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/WeilDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points

/-!
# The point set of a subspace

## Main definitions

* `AlgebraicGeometry.Space.subspacePointSet`: the image of `|Z|` in `|X|`, for a subfunctor `Z` of
  `X`

## References

* [Stacks Project, Tag 0ENJ](https://stacks.math.columbia.edu/tag/0ENJ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The image of `|Z|` in `|X|`, for a subfunctor `Z` of `X`. -/
abbrev subspacePointSet (Z : Subfunctor X) : Set (points B S hS X) :=
  Set.range (pointsMap B S hS Z.toFunctor Z.ι)

end AlgebraicGeometry.Space
