/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/PointsOfFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points

/-!
# Points of a fibre product of algebraic spaces

Let `W = X ×_Y Z` be a fibre product of algebraic spaces over a scheme `S`, and let `x` and `z` be
points of `X` and `Z` with the same image in `Y`. The points of `W` above `x` and `z` form a subset
of `|W|`.

## Main definitions

* `AlgebraicGeometry.Space.PointsFibresDiagram`: a cartesian square of algebraic spaces
* `AlgebraicGeometry.Space.fibrePoints`: the set of the points of `W` above `x` and `z`

## References

* [Stacks Project, Tag 0AC1](https://stacks.math.columbia.edu/tag/0AC1)
* [Stacks Project, Tag 0AC2](https://stacks.math.columbia.edu/tag/0AC2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A cartesian square of algebraic spaces over `S` with the morphisms `W ⟶ Z`, `W ⟶ X`, `X ⟶ Y` and
`Z ⟶ Y`. -/
@[stacks 0AC1]
structure PointsFibresDiagram (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) where
  /-- The upper left corner of the square. -/
  W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u
  /-- The lower left corner of the square. -/
  Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u
  /-- The upper right corner of the square. -/
  X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u
  /-- The lower right corner of the square. -/
  Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u
  /-- The upper left corner is an algebraic space. -/
  W_isAlgebraicSpace : IsAlgebraicSpace B S hS W
  /-- The lower left corner is an algebraic space. -/
  Z_isAlgebraicSpace : IsAlgebraicSpace B S hS Z
  /-- The upper right corner is an algebraic space. -/
  X_isAlgebraicSpace : IsAlgebraicSpace B S hS X
  /-- The lower right corner is an algebraic space. -/
  Y_isAlgebraicSpace : IsAlgebraicSpace B S hS Y
  /-- The left vertical morphism. -/
  q : W ⟶ Z
  /-- The upper horizontal morphism. -/
  p : W ⟶ X
  /-- The right vertical morphism. -/
  f : X ⟶ Y
  /-- The lower horizontal morphism. -/
  g : Z ⟶ Y
  /-- The displayed square is cartesian. -/
  isPullback : IsPullback p q f g

/-- The set of the points of `W = X ×_Y Z` above a point `x` of `X` and a point `z` of `Z` that have
the same image in `Y`. -/
@[stacks 0AC2]
def fibrePoints {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    (D : PointsFibresDiagram B S hS) (x : points B S hS D.X) (z : points B S hS D.Z)
    (_h : pointsMap B S hS D.X D.f x = pointsMap B S hS D.Z D.g z) :
    Set (points B S hS D.W) :=
  {w | pointsMap B S hS D.W D.p w = x ∧ pointsMap B S hS D.W D.q w = z}

end AlgebraicGeometry.Space

end
