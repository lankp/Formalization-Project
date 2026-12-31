/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/ProperFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType

/-!
# Proper morphisms in cartesian squares of presheaves

In a cartesian square of presheaves whose corners are algebraic spaces, the base change of a proper
morphism is proper.

## Main results

* `AlgebraicGeometry.Space.isProper_of_isPullback`: the statement above.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 04WP, 0EPD
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 0EPD, first assertion.** In a cartesian square of algebraic spaces over `S`, the base
change `f'` of a proper morphism `f` is proper. -/
@[stacks 0EPD "first assertion: the base change of a proper morphism is proper"]
theorem isProper_of_isPullback
    {X' X Y' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (hX' : IsAlgebraicSpace B S hS X') (hX : IsAlgebraicSpace B S hS X)
    (hY' : IsAlgebraicSpace B S hS Y') (hY : IsAlgebraicSpace B S hS Y)
    (sq : IsPullback g' f' f g) (hf : IsProper B S hS f) :
    IsProper B S hS f' :=
  (isProper_isStableUnderBaseChange B S hS).of_isPullback
    (isPullback_homMk B S hS hX hY' hY hX' sq) hf

end AlgebraicGeometry.Space

end
