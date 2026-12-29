/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/DiagonalGysin.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Immersion
public import SchemeTheory.Divisors.Relative.SmoothSection

/-!
# Gysin maps for diagonals

Let `f : X ⟶ Y` be a smooth morphism of schemes locally of finite type over the base situation
of chapter 42 of the Stacks Project. Then the diagonal `Δ : X ⟶ X ×_Y X` is a regular immersion,
so the Gysin map

`Δ^! ∈ A^*(X ⟶ X ×_Y X)^∧`

of section 42.59 is available; when `f` has constant relative dimension `d` it lies in
`A^d(X ⟶ X ×_Y X)`.

## Main results

* `DCAG.Chow.isRegularImmersion_diagonal_of_smooth`: the diagonal of a smooth morphism is a
  regular immersion.

## References

* [Stacks Project, Section 42.60 (Tag 0FBR)](https://stacks.math.columbia.edu/tag/0FBR)
* [Stacks Project, Tag 067R](https://stacks.math.columbia.edu/tag/067R)
* [Stacks Project, Tag 0FF3](https://stacks.math.columbia.edu/tag/0FF3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace DCAG.Chow

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The diagonal `Δ : X ⟶ X ×_Y X` of a smooth morphism is a regular immersion. -/
@[stacks 0FBR "the diagonal of a smooth morphism is a regular immersion",
  sga "6 VII 1.10" "special case",
  sga "6 VIII 1.3" "special case"]
theorem isRegularImmersion_diagonal_of_smooth [Smooth f] :
    DCAG.AlgebraicGeometry.RegularIdealSheaf.IsRegularImmersion (pullback.diagonal f) :=
  DCAG.AlgebraicGeometry.isRegularImmersion_of_smooth_section (pullback.fst f f)
    (pullback.diagonal f) (pullback.diagonal_fst f)

end DCAG.Chow

end
