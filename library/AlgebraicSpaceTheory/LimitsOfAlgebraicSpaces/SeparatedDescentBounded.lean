/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/SeparatedDescentBounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
import all AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.Perfect.Limits

/-!
# Descending separatedness along systems with bounded base changes

The forms of the descent of absolute separatedness to a stage of an inverse system in which the
bound on the index is replaced by a bound on the base changes of the stages along affine points
(`AlgebraicGeometry.Space.HasBoundedBaseChanges`), together with the size bounds on products of
the site they use.

These declarations supplement
`AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent`
and live in their own module.

## References

* [Stacks Project, Tag 084V](https://stacks.math.columbia.edu/tag/084V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Sizes of products of the site -/

/-- The underlying scheme of a product in the big fppf site of `S` is no larger than the larger
of the two factors: it is their fibre product over `S`, and Stacks 000R (1) bounds a fibre
product of schemes by its two factors. -/
theorem size_toScheme_obj_prod_le (Z W : BigFppfOver B S hS) :
    ((BigFppfOver.toScheme B S hS).obj (Z ⨯ W)).size ≤
      max ((BigFppfOver.toScheme B S hS).obj Z).size
        ((BigFppfOver.toScheme B S hS).obj W).size := by
  have hterm : IsTerminal (Over.mk (𝟙 (B.obj hS))) := Over.mkIdTerminal
  have hpb := (IsPullback.of_isLimit_binaryFan_of_isTerminal (prodIsProd Z W) hterm).map
    (BigFppfOver.toScheme B S hS)
  exact (Scheme.size_congr hpb.isoPullback).trans_le (Scheme.size_pullback_le _ _)

/-! ### Separatedness descends to a stage -/

section Descent

/-- Pullbacks in presheaves on the big fppf site of `S`, as a shortcut (instance search for
`HasLimit (cospan f g)` there times out without it). -/
private instance (priority := high) hasPullback_presheaf_separatedDescentBounded
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

end Descent

end AlgebraicGeometry.Space

end
