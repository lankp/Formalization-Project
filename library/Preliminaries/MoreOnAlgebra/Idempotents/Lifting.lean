/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Idempotents/Lifting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal

/-!
# Ideals contained in the Jacobson radical

## Main definitions

* `IsContainedInJacobson`: an ideal is contained in the Jacobson radical of the ring.
-/

@[expose] public section

/-- The ideal `I` is contained in the Jacobson radical of `A`, the intersection of the maximal
ideals. -/
def IsContainedInJacobson {A : Type*} [CommRing A] (I : Ideal A) : Prop :=
  I ≤ (⊥ : Ideal A).jacobson
