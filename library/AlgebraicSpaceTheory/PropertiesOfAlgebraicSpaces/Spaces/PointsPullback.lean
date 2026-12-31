/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOfPullback

/-!
# Points of a cartesian square of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.exists_point_of_isPullback`: for a cartesian square of algebraic spaces,
  the map $|W| \to |Z| \times_{|Y|} |X|$ is surjective.

## References

* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- In a cartesian square of algebraic spaces over `S`, a point of `Z` and a point of `X` with the
same image in `Y` are the images of a point of `W`. -/
@[stacks 03H4]
theorem exists_point_of_isPullback (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {W Z X Y : AlgebraicSpaces B S hS}
    {p : W ⟶ Z} {q : W ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y}
    (sq : IsPullback p q g f)
    (z : points B S hS Z.1) (x : points B S hS X.1)
    (h : pointsMap B S hS Z.1 g.hom z = pointsMap B S hS X.1 f.hom x) :
    ∃ w : points B S hS W.1,
      pointsMap B S hS W.1 p.hom w = z ∧ pointsMap B S hS W.1 q.hom w = x :=
  exists_points_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS sq) z x h

end AlgebraicGeometry.Space

end
