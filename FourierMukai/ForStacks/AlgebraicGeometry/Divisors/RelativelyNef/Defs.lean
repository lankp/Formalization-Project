/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatAmple.Defs

/-!
# Relatively nef `ℚ`-Cartier divisors

Let $h \colon Y \to W$ be a proper morphism and let `Y` be normal.  A `ℚ`-Cartier divisor on `Y` is
`h`-nef if its degree is nonnegative on every curve in a fibre of `h`.

## Main definitions

* `AlgebraicGeometry.IsRelativelyNef`: relatively nef `ℚ`-Cartier divisors.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definitions 9.4 (2)
  and 10.5.

## Tags

nef divisor, degree, curve
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- **Definition 9.4 (2)** (`def:vanishing-morphisms`), `h`-nef divisors: a `ℚ`-Cartier divisor `D`
such that, for every $r > 0$ for which $rD$ is Cartier, the degree
$\frac{1}{r} \deg(\mathcal{O}_Y(rD)|_C)$ is nonnegative on every integral closed subscheme `C` of
dimension one of a fibre of `h`.  Here `E` is the divisor $rD$ with integral coefficients.

Source statement: "Let $h\colon Y \to W$ be a proper morphism.  For a $\mathbb{Q}$-Cartier divisor
on $Y$, the notions $h$-nef and $h$-big are those of [Murayama, Definition 2.5]."

It is enough to test one `r`, `AlgebraicGeometry.isRelativelyNef_iff`.  Only the notion `h`-nef is
defined here.

This is also the notion of **Definition 10.5** (`def:klt-models-divisors`), for the structure
morphism $\rho$ of a model.  Source statement: "We say that $D$ is $\rho$-nef if its degree on every
curve in a fiber of $\rho$ is non-negative." -/
@[paper Lan26m "def:vanishing-morphisms" "(2, nef)", paper Lan26m "def:klt-models-divisors" "(nef)"]
def IsRelativelyNef {Y W : Scheme.{u}} [IsNormal Y] [IsLocallyNoetherian Y] (h : Y ⟶ W)
    [IsProper h] (D : AlgebraicCycle Y ℚ) : Prop :=
  IsRatCartier D ∧ ∀ (r : ℕ) (E : AlgebraicCycle Y ℤ) (_ : 0 < r) (_ : E.toRat = r • D)
    (_ : E.IsLocallyPrincipal)
    (_ : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (divisorSheaf E))
    (w : W) (C : Scheme.{u}) (i : C ⟶ h.fiber w) (_ : IsClosedImmersion i) (_ : IsIntegral C)
    (hC : topologicalKrullDim C = 1), 0 ≤ relativeCurveDegree h E r i hC.le

end AlgebraicGeometry
