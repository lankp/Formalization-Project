/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/EtalePullbackComponents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.WeilDivisor
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import Preliminaries.Topology.Dimension.Codimension

/-!
# The points of the inverse image of a subspace

The set of points of the inverse image of a subfunctor `Z` of `Y` along `f : X ⟶ Y` is the inverse
image of the set of points of `Z`.

## Main results

* `AlgebraicGeometry.Space.subspacePointSet_preimage`: the statement above.
* `AlgebraicGeometry.Space.preimage_pointsMap_preimage_pointsMap`: the inverse image of a set of
  points under a composite.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 083Q
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The set of points of the inverse image of a subfunctor is the inverse image of its set of
points. -/
theorem subspacePointSet_preimage (f : X ⟶ Y) (Z : Subfunctor Y) :
    subspacePointSet B S hS X (Z.preimage f) =
      pointsMap B S hS X f ⁻¹' subspacePointSet B S hS Y Z := by
  simpa using (preimage_image_pointsMap_of_isPullback B S hS
    (Subfunctor.isPullback_preimage f Z) Set.univ).symm

/-- The inverse image under `a` of the inverse image under `b` of a set of points is its inverse
image under `a ≫ b`. -/
theorem preimage_pointsMap_preimage_pointsMap {Y₁ Y₂ Y₃ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (a : Y₁ ⟶ Y₂) (b : Y₂ ⟶ Y₃) (T : Set (points B S hS Y₃)) :
    pointsMap B S hS _ a ⁻¹' (pointsMap B S hS _ b ⁻¹' T) = pointsMap B S hS _ (a ≫ b) ⁻¹' T := by
  rw [pointsMap_comp, Set.preimage_comp]

end AlgebraicGeometry.Space

end
