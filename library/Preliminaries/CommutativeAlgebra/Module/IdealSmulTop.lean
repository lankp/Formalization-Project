/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/IdealSmulTop.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.Operations

/-!
# An ideal acting on the whole ring

Scaling the top submodule of `R` by an ideal `I` gives back `I`.
-/

@[expose] public section

/-- `I • (⊤ : Submodule R R) = I`: an ideal acting on the whole ring recovers itself. -/
theorem Ideal.smul_top_eq_self {R : Type*} [CommRing R] (I : Ideal R) :
    I • (⊤ : Submodule R R) = I := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
