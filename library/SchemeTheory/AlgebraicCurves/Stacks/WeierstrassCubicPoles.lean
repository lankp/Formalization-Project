/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/WeierstrassCubicPoles.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.DualNumber
public import SchemeTheory.AlgebraicCurves.Stacks.WeierstrassCubicCharts

/-!
# Pole orders at the zero section of a plane Weierstrass cubic

Let `W` be a Weierstrass equation over a commutative ring `R`, with no condition on its
discriminant. Near the zero section `(0 : 1 : 0)` the plane cubic is the chart `D₊(y)` with
equation `Z w = X³`, `w = 1 + a₁X + a₃Z - a₂X² - a₄XZ - a₆Z²`, where `X = x / y` and `Z = z / y`.
Along the zero section `X` is a formal parameter: there is a formal arc
`R[X, Z]/(F(X, 1, Z)) → R⟦X⟧` with `X ↦ X` and `Z ↦ X³ / w`. Since `x = X / Z` and `y = 1 / Z`,
the affine coordinate ring `R[x, y]/(f)` maps to the Laurent series `R((X))` with `x ↦ w / X²` and
`y ↦ w / X³`, and its monomials `xⁱ` and `xⁱ y` acquire poles of the distinct orders `2i` and
`2i + 3` with leading coefficient `1`. This file proves that the elements with a pole of order at
most `3` are the combinations `r + s x + t y`, and those with a pole of order at most `2` the
combinations `r + s x`, with `t` and `s` read off from the leading coefficient. It also sets up the
first-order thickenings of the zero section, with which the tangent of a morphism at the zero
section is computed.

## Implementation notes

The root `w` comes from `HenselianRing` for `R⟦X⟧` at `(X)`, which Mathlib derives from
`X`-adic completeness. Its cubic `T³ - (1 + a₁X - a₂X²)T² - (a₃ - a₄X)X³T + a₆X⁶` is monic, unlike
the equation `Z w(X, Z) = X³` it replaces: it is the equation satisfied by `w(X, X³/T)` at `T = w`.

Pole orders are stated without any order function on `R((X))`, which over a general ring is not
multiplicative: a pole of order at most `n` is a factorization `X⁻ⁿ G` with `G` a power series,
and the leading-coefficient argument is `constantCoeff_eq_zero_of_poleBound`, which only uses that
`R⟦X⟧ → R((X))` is injective.

## References

* [Stacks Project, Tag 072T](https://stacks.math.columbia.edu/tag/072T)
* [J. H. Silverman, *The Arithmetic of Elliptic Curves*, Chapter IV]
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-! ### First-order thickenings of the zero section -/

/-- The truncation `R⟦X⟧ → R[ε]`, `X ↦ ε`. -/
def powerSeriesToDual : PowerSeries R →+* DualNumber R where
  toFun f :=
    TrivSqZeroExt.inl (PowerSeries.constantCoeff f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by simp [PowerSeries.coeff_one]
  map_mul' f g := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
  map_zero' := by simp
  map_add' f g := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-- The truncation of `f` to first order has the constant coefficient of `f` as its real part. -/
@[simp] theorem fst_powerSeriesToDual (f : PowerSeries R) :
    (powerSeriesToDual f).fst = PowerSeries.constantCoeff f := by
  simp [powerSeriesToDual]

/-- The truncation of `f` to first order has the coefficient of `X` in `f` as its
`ε`-coefficient. -/
@[simp] theorem snd_powerSeriesToDual (f : PowerSeries R) :
    (powerSeriesToDual f).snd = PowerSeries.coeff 1 f := by
  simp [powerSeriesToDual]

end AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
