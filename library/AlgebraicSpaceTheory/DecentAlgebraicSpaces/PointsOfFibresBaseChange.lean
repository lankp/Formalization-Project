/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/PointsOfFibresBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibres
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange

/-!
# Base change of the points in a fibre of a cartesian square

Let `W = X ×_Y Z` be a cartesian square of algebraic spaces, `Z' ⟶ Z` a morphism of algebraic spaces
and `W' = W ×_Z Z'`. Then `W' = X ×_Y Z'`, and the points of `W'` above `x` and `z'` map onto the
points of `W` above `x` and the image of `z'`.

## Main definitions

* `AlgebraicGeometry.Space.PointsFibresDiagram.baseChange`: the base change of a cartesian square

## Main results

* `AlgebraicGeometry.Space.surjOn_fibrePoints_baseChange`: the map of the fibres is surjective

## References

* [Stacks Project, Tag 0AC5](https://stacks.math.columbia.edu/tag/0AC5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The base change of a cartesian square of algebraic spaces along a morphism `Z' ⟶ Z` into its
lower left corner. -/
def PointsFibresDiagram.baseChange (D : PointsFibresDiagram B S hS)
    {W' Z' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW' : IsAlgebraicSpace B S hS W') (hZ' : IsAlgebraicSpace B S hS Z')
    {t : Z' ⟶ D.Z} {r : W' ⟶ D.W} {q' : W' ⟶ Z'} (sq : IsPullback r q' D.q t) :
    PointsFibresDiagram B S hS where
  W := W'
  Z := Z'
  X := D.X
  Y := D.Y
  W_isAlgebraicSpace := hW'
  Z_isAlgebraicSpace := hZ'
  X_isAlgebraicSpace := D.X_isAlgebraicSpace
  Y_isAlgebraicSpace := D.Y_isAlgebraicSpace
  q := q'
  p := r ≫ D.p
  f := D.f
  g := t ≫ D.g
  isPullback := sq.paste_horiz D.isPullback

/-- Let `W = X ×_Y Z` be a cartesian square of algebraic spaces and `t : Z' ⟶ Z` a morphism of
algebraic spaces. The points of `W ×_Z Z'` above `x` and `z'` map onto the points of `W` above `x`
and `t(z')`. -/
@[stacks 0AC5]
theorem surjOn_fibrePoints_baseChange (D : PointsFibresDiagram B S hS)
    {W' Z' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW' : IsAlgebraicSpace B S hS W') (hZ' : IsAlgebraicSpace B S hS Z')
    {t : Z' ⟶ D.Z} {r : W' ⟶ D.W} {q' : W' ⟶ Z'} (sq : IsPullback r q' D.q t)
    (x : points B S hS D.X) (z' : points B S hS Z')
    (h : pointsMap B S hS D.X D.f x = pointsMap B S hS Z' (t ≫ D.g) z') :
    Set.SurjOn (pointsMap B S hS W' r)
      (fibrePoints (D.baseChange hW' hZ' sq) x z' h)
      (fibrePoints D x (pointsMap B S hS Z' t z')
        (by rw [h, pointsMap_comp_apply])) := by
  rintro w ⟨rfl, hwq⟩
  obtain ⟨w', rfl, hw'⟩ := exists_points_of_isPullback B S hS sq w z' hwq
  exact ⟨w', ⟨pointsMap_comp_apply B S hS r D.p w', hw'⟩, rfl⟩

end AlgebraicGeometry.Space

end
