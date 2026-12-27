/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Pullback.Defs
public import FourierMukai.Tags.Attribute

/-!
# Log canonical divisors and discrepancies

The scheme `W` need not be excellent or over the rational numbers, as the print assumes.

## Main definitions

* `AlgebraicGeometry.logCanonicalDivisor`: the `ℚ`-divisor $K_W + \Delta$.
* `AlgebraicGeometry.discrepancy`: the discrepancy $a(F, W, \Delta)$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (4).
-/

@[expose] public noncomputable section

open Stacks.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNoetherian W] [IsNormal W] {ω : quasiCoherentDerivedCategory W}

/-- The `ℚ`-divisor $K_W + \Delta$, where $K_W$ is the canonical divisor associated with a dualizing
complex $\omega$ and a rational section `s`. -/
def logCanonicalDivisor (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (Δ : AlgebraicCycle W ℚ) : AlgebraicCycle W ℚ :=
  (s.divisor hω).toRat + Δ

/-- **Definition 9.9 (4)** (`def:pairs`), the discrepancy.

Source statement: "Let $\Delta$ be a $\mathbb{Q}$-divisor on $W$, not necessarily effective, such
that $K_W + \Delta$ is $\mathbb{Q}$-Cartier.  Consider a proper birational morphism $h\colon Y \to
W$ with $Y$ normal. […] Then $K_Y - h^\ast(K_W+\Delta) = \sum_F a(F, W,\Delta)F$, where the sum runs
over all prime divisors of $Y$."

The number $a(F, W, \Delta)$ is the coefficient of $K_Y - h^*(K_W + \Delta)$ at the generic point
`y` of `F`.  At a strict transform it is $-\operatorname{coeff}_P(\Delta)$
(`AlgebraicGeometry.discrepancy_strictTransform`). -/
@[paper Lan26m "def:pairs" "(4)"]
def discrepancy [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) {Δ : AlgebraicCycle W ℚ}
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) (y : Y) : ℚ :=
  canonicalDivisor h hh hω s y - ratCartierPullback h hh.isMaximallyDominating hΔ y

end AlgebraicGeometry
