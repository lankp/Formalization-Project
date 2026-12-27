/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.Data.Rat.Floor
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Basic
public import FourierMukai.Tags.Attribute

/-!
# Weil divisors with rational coefficients on a normal scheme

A Weil divisor is Mathlib's `AlgebraicCycle W ℤ` with `AlgebraicCycle.IsWeilDivisor`: a locally
finite family of integers, indexed by the points of `W`, which is zero outside the points of
codimension one.  A prime divisor is given by its generic point.  A `ℚ`-divisor is the same with
rational coefficients.  On a Noetherian scheme the family is finite.

## Main definitions

* `AlgebraicGeometry.AlgebraicCycle.toRat`: a Weil divisor as a `ℚ`-divisor.
* `AlgebraicGeometry.AlgebraicCycle.roundUp`, `AlgebraicGeometry.AlgebraicCycle.roundDown`: the
  round-up and the round-down of a `ℚ`-divisor.
* `AlgebraicGeometry.AlgebraicCycle.closedSupport`: the support of a divisor, a closed subset.
* `AlgebraicGeometry.principalCycle`: the divisor of a rational function.
* `AlgebraicGeometry.IsDivisorSection`: the condition on the sections of $\mathcal{O}_W(D)$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2 (1).
* [Stacks Project, Tag 0BE3](https://stacks.math.columbia.edu/tag/0BE3)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

variable {W : Scheme.{u}}

/-! ### Divisors with rational coefficients -/

namespace AlgebraicCycle

variable {R T : Type*} [Zero R] [Zero T]

/-- A Weil divisor as a divisor with rational coefficients. -/
def toRat (D : AlgebraicCycle W ℤ) : AlgebraicCycle W ℚ := D.mapRange (↑) Int.cast_zero

/-- The round-up $\lceil D \rceil$ of a `ℚ`-divisor, taken coefficientwise. -/
def roundUp (D : AlgebraicCycle W ℚ) : AlgebraicCycle W ℤ := D.mapRange Int.ceil Int.ceil_zero

/-- The round-down $\lfloor D \rfloor$ of a `ℚ`-divisor, taken coefficientwise. -/
def roundDown (D : AlgebraicCycle W ℚ) : AlgebraicCycle W ℤ := D.mapRange Int.floor Int.floor_zero

/-- The support $\operatorname{Supp}(D)$ of a divisor: the closure of the set of the generic points
of the prime divisors with nonzero coefficient. -/
def closedSupport (D : AlgebraicCycle W R) : Closeds W := ⟨closure D.support, isClosed_closure⟩

end AlgebraicCycle

/-! ### The divisor of a rational function -/

variable [IsNormal W] [IsLocallyNoetherian W]

/-- **Definition 9.2 (1)** (`def:vanishing-divisors`), the divisor of a rational function: the Weil
divisor whose coefficient at a prime divisor `P` is $\operatorname{ord}_P(f)$.

Source statement: "For a rational function $f$ which is nonzero on every connected component, set
$\operatorname{div}(f) := \sum_P \operatorname{ord}_P(f) P$."

It is defined for every rational function; it is zero on the components on which `f` is zero.  The
other notions of this part are Mathlib's or are defined in this file.  A prime divisor is given by
its generic point, a point of codimension one.  A Weil divisor is an `AlgebraicCycle W ℤ` with
`AlgebraicCycle.IsWeilDivisor`, and a `ℚ`-divisor is the same with coefficients in `ℚ`; the sums are
finite on a Noetherian scheme by Mathlib's `Function.locallyFinsupp.finite_support`.  Effective
means `0 ≤ D`.  The support is `AlgebraicGeometry.AlgebraicCycle.closedSupport`, and the roundings
are `AlgebraicGeometry.AlgebraicCycle.roundUp` and `AlgebraicGeometry.AlgebraicCycle.roundDown`. -/
@[paper Lan26m "def:vanishing-divisors" "(1, divisor of a rational function)"]
noncomputable def principalCycle (f : W.GenericFunctions) : AlgebraicCycle W ℤ where
  toFun := W.orderAt f
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' w _ := Scheme.exists_mem_nhds_finite_support_orderAt f w

/-! ### The sections of the sheaf of a divisor -/

/-- The condition on a rational function `f` to be a section of $\mathcal{O}_W(D)$ over `U`: at the
points `x` of codimension one of `U` on whose component `f` is not zero, the coefficient of
$\operatorname{div}(f) + D$ is nonnegative ([Lan26m, Definition 9.2 (1)]). -/
def IsDivisorSection (D : AlgebraicCycle W ℤ) (U : W.Opens) (f : W.GenericFunctions) : Prop :=
  ∀ x ∈ U, coheight x = 1 → f (W.componentGenericPoint x) ≠ 0 → 0 ≤ W.orderAt f x + D x

end AlgebraicGeometry
