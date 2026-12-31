/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/FlatPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology

/-!
# Inverse images of closed sets of points

## Main results

* `AlgebraicGeometry.Space.isClosed_preimage_pointsMap`: the inverse image of a closed set of points
  along a morphism of algebraic spaces is closed.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0CZG, 0EP6
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- **Stacks 0EP6, closedness.** The inverse image of a closed set of points along a morphism of
algebraic spaces is closed. -/
@[stacks 0EP6 "closedness",
  stacks 0CZG]
theorem isClosed_preimage_pointsMap
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (_hX : IsAlgebraicSpace B S hS X)
    (_hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    letI : TopologicalSpace (points B S hS X) := pointTopology B S hS X
    letI : TopologicalSpace (points B S hS Y) := pointTopology B S hS Y
    ∀ {T : Set (points B S hS Y)}, IsClosed T →
      IsClosed ((pointsMap B S hS X f) ⁻¹' T) := by
  let _ := pointTopology B S hS X
  let _ := pointTopology B S hS Y
  exact fun _ hT ↦ hT.preimage (continuous_pointsMap B S hS f)

end AlgebraicGeometry.Space

end
