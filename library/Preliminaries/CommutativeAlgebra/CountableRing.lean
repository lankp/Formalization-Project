/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Polynomial.Cardinal
public import Mathlib.FieldTheory.RatFunc.Defs
public import Mathlib.GroupTheory.MonoidLocalization.Cardinality
public import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# Countable rings

The ring `ℤ[√d]`, polynomials in one variable over a countable ring and rational functions over a
countable ring are countable.

## Main results

* `Zsqrtd.instCountable`: `ℤ[√d]` is countable.
* `Polynomial.countable`: the polynomials over a countable ring are countable.
* `RatFunc.instCountable`: the rational functions over a countable ring are countable.
-/

@[expose] public section

open Cardinal

/-- The ring `ℤ[√d]` is countable. -/
instance Zsqrtd.instCountable (d : ℤ) : Countable (ℤ√d) :=
  Function.Injective.countable (f := fun z : ℤ√d ↦ (z.re, z.im)) fun _ _ h ↦
    Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The polynomials in one variable over a countable ring are countable. -/
theorem Polynomial.countable (R : Type*) [Semiring R] [Countable R] : Countable (Polynomial R) :=
  mk_le_aleph0_iff.1 (Polynomial.cardinalMk_le_max.trans (max_le mk_le_aleph0 le_rfl))

/-- The rational functions in one variable over a countable ring are countable. -/
instance RatFunc.instCountable (K : Type*) [CommRing K] [Countable K] : Countable (RatFunc K) :=
  have : Countable (Polynomial K) := Polynomial.countable K
  have : Countable (FractionRing (Polynomial K)) :=
    mk_le_aleph0_iff.1 ((Localization.cardinalMk_le _).trans mk_le_aleph0)
  RatFunc.toFractionRing_injective.countable
