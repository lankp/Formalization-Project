/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Noetherian/ULift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Noetherian rings and universe lifts

`ULift.isNoetherianRing`: the lift of a Noetherian semiring to a larger universe is Noetherian. This
is an instance, so that statements can use `ULift ℤ` as a base ring.
-/

@[expose] public section

universe u v

/-- The lift of a Noetherian semiring to a larger universe is Noetherian. -/
instance ULift.isNoetherianRing {R : Type u} [Semiring R] [IsNoetherianRing R] :
    IsNoetherianRing (ULift.{v, u} R) :=
  isNoetherianRing_of_ringEquiv R ULift.ringEquiv.symm
