/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DivisorSum/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Divisors.EffectiveCartier.Sum
public import SchemeTheory.Divisors.IdealSheafSections

/-!
# The sum of effective Cartier divisors

Let `S` be a scheme and let `D₁`, `D₂` be effective Cartier divisors on `S`, given by their sheaves
of ideals. Their *sum* `D₁ + D₂` is the closed subscheme cut out by the product `𝓘_{D₁} 𝓘_{D₂}`, and
the sum `∑ nᵢ Dᵢ` of finitely many effective Cartier divisors is cut out by `∏ i ∈ s, 𝓘_{Dᵢ} ^ nᵢ`.
Sums of effective Cartier divisors are effective Cartier divisors ([Stacks, Tag 01WU]).

The addition of `AlgebraicGeometry.Scheme.IdealSheafData` is the supremum `⊔`, the intersection of
closed subschemes; the sum of divisors is the multiplication.

## Main results

* `DCAG.Divisors.isEffectiveCartierDivisor_pow`: the `n`-fold sum of an effective Cartier divisor is
  an effective Cartier divisor

## References

* [Stacks Project, Tag 01WT](https://stacks.math.columbia.edu/tag/01WT)
* [Stacks Project, Tag 01WU](https://stacks.math.columbia.edu/tag/01WU)
* [Stacks Project, Tag 01WS](https://stacks.math.columbia.edu/tag/01WS)
* [Stacks Project, Tag 01WR](https://stacks.math.columbia.edu/tag/01WR)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-! ### The sum of effective Cartier divisors

The sum of two effective Cartier divisors is the closed subscheme cut out by the product of their
ideal sheaves ([Stacks, Tag 01WT]). -/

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

/-- The `n`-fold sum of an effective Cartier divisor is an effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_pow {I : X.IdealSheafData}
    (hI : IsEffectiveCartierDivisor I) (n : ℕ) :
    IsEffectiveCartierDivisor (I ^ n) := by
  induction n with
  | zero => simpa [Scheme.IdealSheafData.one_eq_top] using
      (isEffectiveCartierDivisor_top (X := X))
  | succ n ih => simpa [pow_succ] using AlgebraicGeometry.isEffectiveCartierDivisor_mul _ _ ih hI

end DCAG.Divisors

end
