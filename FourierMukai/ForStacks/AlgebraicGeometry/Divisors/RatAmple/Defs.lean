/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorSheaf.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Fiber.Proper
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersection

/-!
# Ample `ℚ`-Cartier divisors and degrees on curves

Let `V` be a normal locally Noetherian scheme.  A `ℚ`-divisor `D` on `V` is ample if
$\mathcal{O}_V(rD)$ is ample for some integer $r \geq 1$ such that $rD$ is Cartier.  For a proper
morphism $h \colon V \to X$, a point `w` of `X` and a proper curve `C` in the fibre of `h` over
`w`, the degree of `D` on `C` is $\frac{1}{r} \deg(\mathcal{O}_V(rD)|_C)$.

## Main definitions

* `AlgebraicGeometry.IsRatAmple`: ample `ℚ`-Cartier `ℚ`-divisors.
* `AlgebraicGeometry.relativeCurveDegree`: the degree of a `ℚ`-Cartier `ℚ`-divisor on a curve in a
  fibre.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 10.5.

## Tags

ample divisor, Cartier divisor, degree, curve
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {V X : Scheme.{u}} [IsNormal V] [IsLocallyNoetherian V]

/-- **Definition 10.5** (`def:klt-models-divisors`), `ρ`-ample divisors: $\mathcal{O}_V(rD)$ is
ample for some integer $r \geq 1$ such that $rD$ is Cartier.  Here `E` is the Weil divisor $rD$ with
integral coefficients.

Source statement: "Suppose that $\rho$ is projective. Let $D$ be a $\mathbb{Q}$-Cartier
$\mathbb{Q}$-divisor on $V$. We say that $D$ is \textbf{$\rho$-ample} if $\mathcal{O}_V(rD)$ is
ample for some integer $r \geq 1$ such that $rD$ is Cartier."

In the source, $\rho \colon V \to X$ is a projective morphism to a local scheme, so `X` is affine,
and a module is ample if and only if it is relatively ample for `ρ`
(`AlgebraicGeometry.isRelativelyAmple_iff_isAmple_of_isAffine`).  The condition does not
involve `ρ`, and it contains that `D` is `ℚ`-Cartier (`AlgebraicGeometry.IsRatAmple.isRatCartier`).
The sheaf of a Cartier divisor is invertible
(`AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal.isInvertible_divisorSheaf`); this is named in
the condition because ampleness is defined for invertible modules. -/
@[paper Lan26m "def:klt-models-divisors" "(ample)"]
def IsRatAmple (D : AlgebraicCycle V ℚ) : Prop :=
  ∃ (r : ℕ) (E : AlgebraicCycle V ℤ) (_ : 0 < r) (_ : E.toRat = r • D) (_ : E.IsLocallyPrincipal)
    (_ : SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf E)),
    Scheme.Modules.IsAmple V (divisorSheaf E)

/-- **Definition 10.5** (`def:klt-models-divisors`), the degree of a `ℚ`-divisor `D` on a curve `C`
in a fibre: $\frac{1}{r} \deg(\mathcal{O}_V(rD)|_C)$.  Here `E` is the Weil divisor $rD$ with
integral coefficients.

Source statement: "A \textbf{curve in a fiber} of $\rho$ is an integral closed subscheme $C$ of
dimension one of $V \times_X \operatorname{Spec}(\kappa(y))$ for some $y \in X$. The
\textbf{degree} of $D$ on $C$ is $\frac{1}{r}\deg(\mathcal{O}_V(rD)|_C)$. Here, the degree of an
invertible module on the proper curve $C$ is that of [Stacks, Tag 0AYR]."

The degree is defined for every closed subscheme of dimension at most one of a fibre.  It depends on
`D` only, not on `r` (`AlgebraicGeometry.relativeCurveDegree_eq_of_toRat_eq`). -/
@[paper Lan26m "def:klt-models-divisors" "(degree)"]
noncomputable def relativeCurveDegree (h : V ⟶ X) [IsProper h] (E : AlgebraicCycle V ℤ) (r : ℕ)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf E)] {w : X}
    {C : Scheme.{u}} (i : C ⟶ h.fiber w) [IsClosedImmersion i] (hC : topologicalKrullDim C ≤ 1) :
    ℚ :=
  (invertibleCurveDegree (X.residueField w) (i ≫ h.fiberToSpecResidueField w) hC
    ((Scheme.Modules.pullback (i ≫ h.fiberι w)).obj (divisorSheaf E)) : ℚ) / r

end AlgebraicGeometry
