/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/FiniteBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteAlgebra
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Completion commutes with finite base change over a local ring

Let `(A, m)` be a Noetherian local ring and `A'` a **local** ring, module-finite over `A` along a
local homomorphism. Then completing `A'` at its own maximal ideal is the same as base-changing it
to the completion of `A`:

`A' ⊗[A] A^ ≅ (A')^`.

Mathlib and this repository already contain both halves of the work. Stacks 07N9
(`AdicCompletion.nonempty_algEquiv_pi_primesOver`) computes `A' ⊗[A] A^` as the **product** of the
completions of the local rings of `A'` at the primes lying over `m`, and Stacks 0394
(`AdicCompletion.nonempty_algEquiv_map_and_finite`) identifies the completion of a local ring at
`m · A'` with its completion at its own maximal ideal. What is missing, and is all that this file
does, is the observation that collapses the product: **over a local `A'` there is exactly one prime
above `m`**, so the product has one factor.

That is `uniqueClosurePrimesOver` below, and it is elementary — a prime of `A'` lying over `m` has
maximal contraction, hence is maximal because `A'` is integral over `A`, hence is *the* maximal
ideal. No hypothesis beyond locality of `A'` is needed, which is worth saying because the plan this
file was built from expected the collapse to need pure inseparability of the fraction field
extension: it does not. Pure inseparability is what makes `A'` local in the first place
(`isLocalRing_integralClosure_of_isPurelyInseparable`), which is a different statement and is also
proved here.

## Main results

* `IsLocalRing.isLocalization_atPrime_maximalIdeal`: a local ring is its own localization at its
  maximal ideal. Needed to feed 07N9 with `A` itself in place of `A` localized at `m`.
* `IsLocalRing.unique_primesOver_maximalIdeal`: **over a local ring integral over a local base
  there is exactly one prime above the maximal ideal.** This is the product-collapsing observation.

## References

* [The Stacks Project, Tag 07N9](https://stacks.math.columbia.edu/tag/07N9)
* [The Stacks Project, Tag 0394](https://stacks.math.columbia.edu/tag/0394)
-/

@[expose] public section

open scoped TensorProduct

open IsLocalRing

namespace IsLocalRing

/-- **A local ring is its own localization at its maximal ideal.**

Every element outside the maximal ideal of a local ring is a unit, so inverting them changes
nothing. Stated because Stacks 07N9 takes the local ring at the prime as a separate carrier with
`[IsLocalization.AtPrime Rp p]`, and at a local base one wants to pass the ring itself. -/
theorem isLocalization_atPrime_maximalIdeal (R : Type*) [CommRing R] [IsLocalRing R] :
    IsLocalization.AtPrime R (maximalIdeal R) :=
  IsLocalization.self fun _ hx => notMem_maximalIdeal.mp hx

/-- **A local ring integral over a local base has exactly one prime over the maximal ideal.**

A prime `P` of `A'` lying over `maximalIdeal A` contracts to a maximal ideal, so `P` is itself
maximal because `A'` is integral over `A`; and `A'` being local, the only maximal ideal is
`maximalIdeal A'`, which does lie over `maximalIdeal A` because the structure map is local.

This is the observation that collapses the product in Stacks 07N9 to a single factor. -/
noncomputable instance unique_primesOver_maximalIdeal (A A' : Type*) [CommRing A] [CommRing A']
    [IsLocalRing A] [IsLocalRing A'] [Algebra A A'] [IsLocalHom (algebraMap A A')]
    [Algebra.IsIntegral A A'] :
    Unique ((maximalIdeal A).primesOver A') where
  default := ⟨maximalIdeal A', inferInstance, inferInstance⟩
  uniq := by
    rintro ⟨P, hPprime, hPover⟩
    have : P.IsPrime := hPprime
    have hmax : P.IsMaximal := by
      refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) P ?_
      rw [← Ideal.LiesOver.over (p := maximalIdeal A) (P := P)]
      infer_instance
    exact Subtype.ext (eq_maximalIdeal hmax)

end IsLocalRing
