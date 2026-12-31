/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-!
# The ring `ℤ[√-3]` and its prime ideal over `2`

The ring `ℤ[√-3]` and its ideal `(2, 1 + √-3)`, over which an arithmetic conic is studied
([Lan26g, Example 8.5]).  This file holds definitions only; the prime ideals of the ring are studied
in
`library/TopicsForDerivedCategoriesInGeometry/SingularityTheory/Examples/ArithmeticConic/Ring.lean`.

## Main definitions

* `DCAG.Examples.ArithmeticConic.primeTwo`: the ideal `(2, 1 + √-3)` of `ℤ[√-3]`.
* `DCAG.Examples.ArithmeticConic.BaseRing`: the ring `ℤ[√-3]` in a given universe.
* `DCAG.Examples.ArithmeticConic.basePrimeTwo`: the ideal `(2, 1 + √-3)` of `BaseRing`.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Example 8.5.
-/

@[expose] public section

universe u

namespace DCAG.Examples.ArithmeticConic

/-- The ideal `(2, 1 + √-3)` of `ℤ[√-3]`. -/
def primeTwo : Ideal (ℤ√(-3)) := Ideal.span {2, ⟨1, 1⟩}

/-- The ring `ℤ[√-3]` in the universe `u`.  An abbreviation, so that the ring structure of `ℤ[√-3]`
applies. -/
abbrev BaseRing : Type u := ULift.{u} (ℤ√(-3))

/-- The prime ideal `(2, 1 + √-3)` of `BaseRing`. -/
def basePrimeTwo : Ideal BaseRing.{u} := primeTwo.comap (ULift.ringEquiv : BaseRing ≃+* ℤ√(-3))

end DCAG.Examples.ArithmeticConic
