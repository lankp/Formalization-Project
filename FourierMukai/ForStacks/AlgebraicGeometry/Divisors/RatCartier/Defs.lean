/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Defs

/-!
# `ℚ`-Cartier divisors

A `ℚ`-divisor `D` on a normal scheme `W` is `ℚ`-Cartier if some multiple `n D`, with `n > 0`, is
locally the divisor of a rational function.

## Main definitions

* `AlgebraicGeometry.IsLocalEquation`: the condition $nD|_U = \operatorname{div}(\psi)$.
* `AlgebraicGeometry.IsRatCartier`: `ℚ`-Cartier divisors.
* `AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal`: Cartier divisors.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2 (2).
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {W : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]

/-- The condition $nD|_U = \operatorname{div}(\psi)$, for a rational function `ψ` which is nonzero
on every connected component.  The components which do not meet `U` put no condition on `D`, so it
makes no difference whether `ψ` is a rational function on `U` or on `W`. -/
structure IsLocalEquation (D : AlgebraicCycle W ℚ) (n : ℕ) (U : W.Opens)
    (ψ : W.GenericFunctions) : Prop where
  /-- The rational function is nonzero on every component. -/
  ne_zero : ∀ η, ψ η ≠ 0
  /-- The coefficients of `n D` on `U` are the orders of `ψ`. -/
  mul_apply_eq : ∀ x ∈ U, n * D x = W.orderAt ψ x

/-- **Definition 9.2 (2)** (`def:vanishing-divisors`), `ℚ`-Cartier divisors.

Source statement: "A $\mathbb{Q}$-divisor $D$ on $W$ is $\mathbb{Q}$-Cartier if there exists an
integer $n > 0$ such that $nD$ is a locally principal Weil divisor.  That is, every point of $W$ has
an open neighborhood $U$ with $nD|_U = \operatorname{div}(\psi)$ for a rational function $\psi$ on
$U$."

That `D` is zero outside the points of codimension one is a consequence,
`AlgebraicGeometry.IsRatCartier.isWeilDivisor`. -/
@[paper Lan26m "def:vanishing-divisors" "(2, Q-Cartier divisors)"]
def IsRatCartier (D : AlgebraicCycle W ℚ) : Prop :=
  ∃ n : ℕ, 0 < n ∧
    ∀ x : W, ∃ (U : W.Opens) (ψ : W.GenericFunctions), x ∈ U ∧ IsLocalEquation D n U ψ

/-- A divisor `D` with integral coefficients is Cartier if it is locally principal: every point has
an open neighbourhood `U` with $D|_U = \operatorname{div}(\psi)$ for a rational function `ψ`. -/
def AlgebraicCycle.IsLocallyPrincipal (D : AlgebraicCycle W ℤ) : Prop :=
  ∀ x : W, ∃ (U : W.Opens) (ψ : W.GenericFunctions), x ∈ U ∧ IsLocalEquation D.toRat 1 U ψ

end AlgebraicGeometry
