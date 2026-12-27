/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Defs
public import FourierMukai.Tags.Attribute

/-!
# Rational linear equivalence of divisors

Two divisors with rational coefficients on a normal scheme are `ℚ`-linearly equivalent if a positive
multiple of their difference is the divisor of a rational function.

## Main definitions

* `AlgebraicGeometry.IsRatLinearlyEquivalent`: `ℚ`-linear equivalence.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 10.5.

## Tags

rational linear equivalence, principal divisor
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

variable {W : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]

/-- **Definition 10.5** (`def:klt-models-divisors`), `ℚ`-linear equivalence: `D` and `D'` are
`ℚ`-linearly equivalent if `r (D - D')` is the divisor of a rational function for an integer
`r ≥ 1`.

Source statement: "Two $\mathbb{Q}$-divisors $D$ and $D^\prime$ on $V$ are
\textbf{$\mathbb{Q}$-linearly equivalent}, written $D \sim_{\mathbb{Q}} D^\prime$, if
$r(D - D^\prime)$ is a principal divisor for some integer $r \geq 1$."

Here `W` is any normal locally Noetherian scheme.  The rational function is nonzero on every
connected component. -/
@[paper Lan26m "def:klt-models-divisors" "(linear equivalence)"]
def IsRatLinearlyEquivalent (D D' : AlgebraicCycle W ℚ) : Prop :=
  ∃ (r : ℕ) (f : W.GenericFunctions), 0 < r ∧ (∀ η, f η ≠ 0) ∧
    r • (D - D') = (principalCycle f).toRat

end AlgebraicGeometry
