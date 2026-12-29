/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DivisorSum/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.EffectiveCartier.Sum
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The sum of effective Cartier divisors

Chapter 31, Divisors. Let `S` be a scheme and let `D₁`, `D₂` be effective Cartier divisors on
`S`, presented as `AlgebraicGeometry.Scheme.IdealSheafData` satisfying
`DCAG.Divisors.IsEffectiveCartierDivisor`. Their *sum* `D = D₁ + D₂` is the closed subscheme
cut out by the product `𝓘_{D₁} 𝓘_{D₂}` of their sheaves of ideals, and the same product
expresses the sum `∑ nᵢ Dᵢ` of finitely many effective Cartier divisors with nonnegative
integer multiplicities as `∏ i ∈ s, 𝓘_{Dᵢ} ^ nᵢ`.

**The construction is Mathlib's.** `AlgebraicGeometry.Scheme.IdealSheafData` is an
`IdemCommSemiring`, so the product of two quasi-coherent sheaves of ideals and the `n`-th power
of one are already available, as are associativity, commutativity and the unit `⊤` — and
`AlgebraicGeometry.Scheme.IdealSheafData.subscheme` turns the result back into a closed
subscheme. So nothing is constructed here; the three Mathlib declarations that carry the content
of [Stacks, Tag 01WT](https://stacks.math.columbia.edu/tag/01WT) are recorded with
`add_to_stacks` below, and what this file adds is the theorem that makes the definition useful,
[Stacks, Tag 01WU](https://stacks.math.columbia.edu/tag/01WU).

**A warning on notation.** Mathlib's `Add` on `IdealSheafData` is `⊔`, which
on closed subschemes is the scheme-theoretic *intersection*, not the sum of divisors. The sum of
effective Cartier divisors is the `Mul`, and `n • D` in the divisor sense is `𝓘_D ^ n`, never
`n • 𝓘_D`. Every statement below is phrased in `*` and `^` for that reason.

## Main results

* `AlgebraicGeometry.isEffectiveCartierDivisor_mul`: **Stacks Tag 01WU**, the sum of two effective
  Cartier divisors is an effective Cartier divisor.
* `DCAG.Divisors.isEffectiveCartierDivisor_pow`: the `n`-fold sum `nD` of an effective Cartier
  divisor is an effective Cartier divisor, for every `n`, including `n = 0` where it is the empty
  divisor. This is the form the proof of
  [Stacks, Tag 0A27](https://stacks.math.columbia.edu/tag/0A27) consumes, where `nx` is the
  `n`-fold sum of a closed point.
The base case of both inductions, `DCAG.Divisors.isEffectiveCartierDivisor_top`, is not
proved here: it is `SchemeTheory.Divisors.IdealSheafSections`, which this
module imports.

## Implementation notes

Tag 01WU is affine-local and the whole of it is the source's own one-line proof: a product of
two nonzerodivisors is a nonzerodivisor. Both directions of the affine-local characterization
[Stacks, Tag 01WS](https://stacks.math.columbia.edu/tag/01WS) are available in the form that takes
and produces a principal ideal with a nonzerodivisor generator,
`DCAG.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor` and
`DCAG.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen`, so no quotient chart and
no pullback square appears here: the two generators are produced on two affine opens, shrunk onto
a common basic open with `AlgebraicGeometry.exists_basicOpen_le_affine_inter`, and stay
nonzerodivisors there because the sections of a basic open are a localization —
`DCAG.Divisors.isRegular_res_of_eq_basicOpen`. The ideal of the product on that basic open is
the product of the two principal ideals by
`AlgebraicGeometry.Scheme.IdealSheafData.ideal_mul` together with
`AlgebraicGeometry.Scheme.IdealSheafData.map_ideal`, and
`Ideal.span_singleton_mul_span_singleton` makes it principal on the product of the generators.

The power and the finite product are then inductions on `Mathlib`'s `pow_succ` and
`Finset.cons_induction`, with `DCAG.Divisors.isEffectiveCartierDivisor_top` as the base case,
since `𝓘 ^ 0 = 1 = ⊤` is the empty subscheme. No separate definition of `∑ nᵢ Dᵢ` is introduced:
it is `∏ i ∈ s, D i ^ n i` in Mathlib's commutative monoid, and a named wrapper would be a second
spelling of one operation.

## References

* [Stacks Project, Tag 01WT](https://stacks.math.columbia.edu/tag/01WT)
* [Stacks Project, Tag 01WU](https://stacks.math.columbia.edu/tag/01WU)
* [Stacks Project, Tag 01WS](https://stacks.math.columbia.edu/tag/01WS)
* [Stacks Project, Tag 01WR](https://stacks.math.columbia.edu/tag/01WR)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-! ### Tag 01WT: the construction, which is Mathlib's

The sum `D₁ + D₂` of two effective Cartier divisors is the closed subscheme cut out by the
product of their sheaves of ideals; the product of quasi-coherent sheaves of ideals is Mathlib's
`Mul` on `IdealSheafData`, the `n`-fold sum is its `Pow`, and
`AlgebraicGeometry.Scheme.IdealSheafData.subscheme` is the passage back to a closed subscheme.
-/

add_to_stacks 01WT "the sum of two effective Cartier divisors, as the product of their sheaves
of ideals" AlgebraicGeometry.Scheme.IdealSheafData.instMul

add_to_stacks 01WT "the `n`-fold sum `nD` of the remark following the definition; the general
sum `∑ nᵢ Dᵢ` is the `Finset` product of these" AlgebraicGeometry.Scheme.IdealSheafData.instPowNat
add_to_sga "1 III 7.1" "partial" AlgebraicGeometry.Scheme.IdealSheafData.instPowNat

add_to_stacks 01WT "the defining ideal of the sum on an affine open is the product of the two
defining ideals, so the construction computes what the definition says"
AlgebraicGeometry.Scheme.IdealSheafData.ideal_mul

namespace DCAG.Divisors

variable {X : Scheme.{u}}

/-- **The `n`-fold sum of an effective Cartier divisor is an effective Cartier divisor.** This is
the remark following Tag 01WT in the case of one divisor, and the form the proof of Tag 0A27
consumes: for a closed point `x` whose local ring is a discrete valuation ring, `nx` is an
effective Cartier divisor for every `n`. -/
theorem isEffectiveCartierDivisor_pow {I : X.IdealSheafData}
    (hI : IsEffectiveCartierDivisor I) (n : ℕ) :
    IsEffectiveCartierDivisor (I ^ n) := by
  induction n with
  | zero => simpa [Scheme.IdealSheafData.one_eq_top] using
      (isEffectiveCartierDivisor_top (X := X))
  | succ n ih => simpa [pow_succ] using AlgebraicGeometry.isEffectiveCartierDivisor_mul _ _ ih hI

end DCAG.Divisors

end
