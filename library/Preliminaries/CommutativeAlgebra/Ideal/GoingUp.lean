/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/GoingUp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Preliminaries.Tags.StacksAttribute

/-!
# Integral algebras over a field

## Main results

* `Algebra.IsIntegral.isMaximal_of_isPrime`: every prime ideal of an integral algebra over a field
  is maximal.

A domain that is finite or integral over a field is a field by Mathlib's
`IsField.of_isDomain_of_finite` and `isField_of_isIntegral_of_isField'`.

## References

* [Stacks Project, Tag 00GS](https://stacks.math.columbia.edu/tag/00GS)
-/

@[expose] public section

add_to_stacks 00GS "(1)" IsField.of_isDomain_of_finite

add_to_stacks 00GS "(2)" isField_of_isIntegral_of_isField'

/-- Every prime ideal of an integral algebra over a field is maximal: its contraction to the field
is the zero ideal, which is maximal. -/
@[stacks 00GS]
theorem Algebra.IsIntegral.isMaximal_of_isPrime {k S : Type*} [Field k] [CommRing S] [Algebra k S]
    [Algebra.IsIntegral k S] (P : Ideal S) [P.IsPrime] : P.IsMaximal :=
  Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := k) P <| by
    rw [Ideal.eq_bot_of_prime (P.under k)]
    exact Ideal.bot_isMaximal
