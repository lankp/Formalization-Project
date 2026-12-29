/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Sets of primes with zero intersection

A set of nonzero prime ideals of a domain whose intersection is zero is not closed in the prime
spectrum, since its closure contains the generic point.

## Main results

* `PrimeSpectrum.not_isClosed_of_forall_eq_zero`: such a set is not closed.
-/

public section

/-- A set of nonzero prime ideals of a domain whose intersection is zero is not closed in the
prime spectrum. -/
theorem PrimeSpectrum.not_isClosed_of_forall_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {Z : Set (PrimeSpectrum R)} (h₀ : ⊥ ∉ Z) (h : ∀ a : R, (∀ y ∈ Z, a ∈ y.asIdeal) → a = 0) :
    ¬ IsClosed Z := by
  intro hZ
  obtain ⟨s, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus Z).1 hZ
  exact h₀ fun a ha ↦ h a fun y hy ↦ hy ha
