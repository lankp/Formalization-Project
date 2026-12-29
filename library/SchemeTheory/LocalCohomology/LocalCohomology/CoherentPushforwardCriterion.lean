/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LocalCohomology/CoherentPushforwardCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Basic
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties

/-!
# The dimension bound at a non-generic point of an integral scheme

Let `Z` be an integral locally Noetherian scheme and let `w` be a point of `Z` other than its
generic point. Write `A = 𝒪_{Z,w}` and `Â` for the completion of `A` at its maximal ideal. This
file proves that every associated component of `Â` has dimension at least one:
`dim(Â/𝔭) ≥ 1` for every associated prime `𝔭` of `Â`. Consequently such a component has
dimension exactly one as soon as it does not have dimension at least two.

The argument is purely local: `w` is not the generic point, so `A` has Krull dimension at least
one, hence is not a field; a nonzero element of its maximal ideal is then a regular element
because `A` is a domain, so `A` has depth at least one; depth is unchanged by completion
([Stacks, Tag 07NW]) and is bounded by `dim(Â/𝔭)` at an associated prime
([Stacks, Tag 0BK4]).

## Main results

* `DCAG.LocalCohomology.one_le_depth_of_isSMulRegular`: a finite nontrivial module over a
  local ring on which some element of the maximal ideal acts regularly has depth at least one.
* `DCAG.LocalCohomology.one_le_depth_of_maximalIdeal_ne_bot`: a Noetherian local domain which
  is not a field has depth at least one.

## Implementation notes

Associated primes are taken in the Stacks Project's sense (`IsAssociatedPrimeStacks`, the
annihilator of a single element); the passage to Mathlib's `associatedPrimes` is
`DCAG.LocalCohomology.mem_associatedPrimes_of_isAssociatedPrimeStacks`.

Krull dimensions live in `WithBot ℕ∞`, so the final arithmetic step — that `1 ≤ d` and `d < 2`
force `d = 1` — is done by case analysis on the bottom and top elements rather than by `omega`.

The specialization order on the points of a scheme is used only through
`AlgebraicGeometry.Scheme.le_iff_specializes` and `Order.coheight_add_one_le`, so no
antisymmetry of that order is needed: the strict inequality `w < genericPoint Z` is produced
from `Inseparable.eq` in the T0 space `Z`.

## References

* [Stacks Project, Tag 0BK3](https://stacks.math.columbia.edu/tag/0BK3)
* [Stacks Project, Tag 0BK4](https://stacks.math.columbia.edu/tag/0BK4)
* [Stacks Project, Tag 07NW](https://stacks.math.columbia.edu/tag/07NW)
* [Stacks Project, Tag 0AWC](https://stacks.math.columbia.edu/tag/0AWC)
* [Stacks Project, Tag 02IZ](https://stacks.math.columbia.edu/tag/02IZ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace DCAG.LocalCohomology

/-! ### Depth at least one -/

/-- A finite nontrivial module over a local ring on which some element of the maximal ideal acts
regularly has depth at least one along the maximal ideal: that one element is a regular sequence
of length one, and its terms lie in the maximal ideal. -/
theorem one_le_depth_of_isSMulRegular {A : Type*} [CommRing A] [IsLocalRing A] {M : Type*}
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Nontrivial M] {a : A}
    (ha : a ∈ maximalIdeal A) (hreg : IsSMulRegular M a) :
    1 ≤ Module.depth A (maximalIdeal A) M := by
  have hmem : ∀ r ∈ [a], r ∈ maximalIdeal A := by
    intro r hr
    rw [List.mem_singleton] at hr
    exact hr ▸ ha
  have hseq : RingTheory.Sequence.IsRegular M [a] :=
    RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal M hmem
      ((RingTheory.Sequence.isWeaklyRegular_singleton_iff M a).mpr hreg)
  rw [Module.depth]
  split_ifs with h
  · exact le_top
  · exact le_iSup₂_of_le [a] ⟨hmem, hseq⟩ (by simp)

/-- A Noetherian local domain which is not a field has depth at least one: any nonzero element
of the maximal ideal is a nonzerodivisor, hence a regular sequence of length one. -/
theorem one_le_depth_of_maximalIdeal_ne_bot {A : Type*} [CommRing A] [IsDomain A]
    [IsLocalRing A] (h : maximalIdeal A ≠ ⊥) :
    1 ≤ Module.depth A (maximalIdeal A) A := by
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ maximalIdeal A, a ≠ 0 := by
    by_contra hc
    refine h (le_antisymm (fun a ha => ?_) bot_le)
    rw [Submodule.mem_bot]
    by_contra ha0
    exact hc ⟨a, ha, ha0⟩
  have hreg : IsSMulRegular A a := fun b c (hbc : a • b = a • c) =>
    mul_left_cancel₀ ha0 hbc
  exact one_le_depth_of_isSMulRegular ha hreg

end DCAG.LocalCohomology

end
