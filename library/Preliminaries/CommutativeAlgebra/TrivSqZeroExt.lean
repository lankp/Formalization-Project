/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finiteness of trivial square-zero extensions

For a finite module `M` over a commutative ring `R`, the trivial square-zero extension `R ⊕ M` is a
finite `R`-module.  In particular the dual numbers `R[ε]` are finite over `R`, and Noetherian if `R`
is.

## Main results

* `TrivSqZeroExt.instModuleFinite`: `R ⊕ M` is a finite `R`-module.
* `DualNumber.instIsNoetherianRing`: `R[ε]` is Noetherian for `R` Noetherian.

## Tags

square-zero extension, dual numbers, finite module, Noetherian ring
-/

@[expose] public section

/-- The trivial square-zero extension of a commutative ring by a finite module is a finite
module. -/
instance TrivSqZeroExt.instModuleFinite {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : Module.Finite R (TrivSqZeroExt R M) :=
  inferInstanceAs (Module.Finite R (R × M))

/-- The ring of dual numbers over a Noetherian ring is Noetherian.  AxiomMath has the statement for
all square-zero extensions by finite modules, `TrivSqZeroExt.isNoetherianRing`; this file uses
Mathlib only. -/
instance DualNumber.instIsNoetherianRing {R : Type*} [CommRing R] [IsNoetherianRing R] :
    IsNoetherianRing (DualNumber R) :=
  IsNoetherianRing.of_finite R (DualNumber R)
