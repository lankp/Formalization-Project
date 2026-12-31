/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/RingTheory/Jacobson/Ideal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal

/-!
# Ideals contained in the Jacobson radical

`le_ringJacobson_iff_isUnit_one_add`: an ideal `I` lies in the Jacobson radical if and only if every
element of `1 + I` is a unit.

## References

* [Stacks Project, Tag 0AME](https://stacks.math.columbia.edu/tag/0AME)
-/

@[expose] public section

variable {R : Type*} [CommRing R]

namespace Ideal

/-- An ideal `I` lies in the Jacobson radical if and only if every element of `1 + I` is a unit. -/
@[stacks 0AME "(1) ⇔ (2)"]
theorem le_ringJacobson_iff_isUnit_one_add (I : Ideal R) :
    I ≤ Ring.jacobson R ↔ ∀ x ∈ I, IsUnit (1 + x) := by
  rw [← Ideal.jacobson_bot]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ Ideal.mem_jacobson_bot.2 fun y ↦ ?_⟩
  · simpa [add_comm] using (Ideal.mem_jacobson_bot.1 (h hx)) 1
  · simpa [add_comm] using h _ (I.mul_mem_right y hx)

end Ideal
