/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Spaces.PointsBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothTfae

/-!
# Smoothness at a point read on a base change

For a cartesian square of algebraic spaces whose right-hand morphism `f` is flat and locally of
finite presentation, smoothness of the base change `f'` gives smoothness of `f` at every point
of its source lying over a point in the image of the base morphism.

## Main results

* `AlgebraicGeometry.Space.isSmoothAt_of_isSmooth_of_isPullback`: if `f'` is smooth, then `f` is
  smooth at every point `x` whose image in the base is the image of a point of the base of `f'`.

## Implementation notes

The proof lifts `x` to a point of the fiber product (Stacks 03H4,
`AlgebraicGeometry.Space.exists_points_of_isPullback`), where `f'` is smooth (Stacks 03ZF,
`AlgebraicGeometry.Space.isSmooth_tfae`), and reads smoothness back on `f` by Stacks 02V4 for a
flat morphism locally of finite presentation
(`AlgebraicGeometry.Space.isSmoothAt_iff_isSmoothAt_of_isPullback`).

## References

* [Stacks Project, Tags 02V4, 03H4, 03ZF](https://stacks.math.columbia.edu)
-/

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X₁ X₀ Y₁ Y₀ : AlgebraicSpaces B S hS} {g' : X₁ ⟶ X₀} {f' : X₁ ⟶ Y₁} {f : X₀ ⟶ Y₀}
  {g : Y₁ ⟶ Y₀}

/-- For a cartesian square of algebraic spaces whose right-hand morphism `f` is flat and
locally of finite presentation, if the base change `f'` is smooth, then `f` is smooth at every
point `x` of its source whose image is the image of a point `b` of the base of `f'` (Stacks 02V4,
03H4, 03ZF). -/
theorem isSmoothAt_of_isSmooth_of_isPullback (sq : IsPullback g' f' f g)
    (hfl : IsFlat B S hS f.hom) (hfp : IsLocallyOfFinitePresentation B S hS f.hom)
    (hf' : IsSmooth B S hS f'.hom) (x : points B S hS X₀.1) (b : points B S hS Y₁.1)
    (hb : pointsMap B S hS Y₁.1 g.hom b = pointsMap B S hS X₀.1 f.hom x) :
    IsSmoothAt B S hS f.hom x := by
  obtain ⟨w, rfl, -⟩ := exists_points_of_isPullback B S hS (sq.map (ObjectProperty.ι _)) x b
    hb.symm
  have h₁₂ := (isSmooth_tfae B S hS X₁.2 Y₁.2 f'.hom).out 1 2
  exact (isSmoothAt_iff_isSmoothAt_of_isPullback B S hS sq hfl hfp w).mp (h₁₂.mp hf' w)

end AlgebraicGeometry.Space
