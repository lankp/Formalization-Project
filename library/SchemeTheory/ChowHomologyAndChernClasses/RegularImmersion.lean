/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/DiagonalGysin.lean
StacksFrontier/AlgebraicGeometry/Chow/BivariantLemmas/RegularImmersionGysinComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.Relative.SmoothSection

/-!
# Diagonals of smooth morphisms

## Main results

* `DCAG.Chow.isRegularImmersion_diagonal_of_smooth`: the diagonal `Δ : X ⟶ X ×_Y X` of a smooth
  morphism is a regular immersion.

## References

* [Stacks Project, Tag 067R](https://stacks.math.columbia.edu/tag/067R)
* [Stacks Project, Tag 0FBR](https://stacks.math.columbia.edu/tag/0FBR)
* [Stacks Project, Tag 0FF0](https://stacks.math.columbia.edu/tag/0FF0)
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace DCAG.Chow

/-- The diagonal `Δ : X ⟶ X ×_Y X` of a smooth morphism is a regular immersion. -/
@[stacks 0FBR "the diagonal of a smooth morphism is a regular immersion",
  sga "6 VII 1.10" "special case",
  sga "6 VIII 1.3" "special case"]
theorem isRegularImmersion_diagonal_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
    IsRegularImmersion (pullback.diagonal f) :=
  DCAG.AlgebraicGeometry.isRegularImmersion_of_smooth_section (pullback.fst f f)
    (pullback.diagonal f) (pullback.diagonal_fst f)

add_to_stacks 0FF0 "first assertion: the composite of two regular immersions of schemes locally \
of finite type over the base is a regular immersion; local finite type over the base is not \
used, and the assertion is DCAG 067Q" DCAG.AlgebraicGeometry.isRegularImmersion_comp

end DCAG.Chow
