/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/RingTheory/Jacobson/Ideal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal

/-! # Ideals contained in the Jacobson radical

Stacks tag 0AME: for an ideal `I` of a ring `R`, containment in the Jacobson radical is
equivalent to every element of `1 + I` being a unit; and when that holds, an element of `R`
whose image in `R/I` is a unit was already a unit in `R`.

Mathlib has both facts *elementwise* rather than at the level of an ideal:
`Ideal.mem_jacobson_bot` characterises membership in `jacobson ⊥` by `∀ y, IsUnit (x * y + 1)`,
and `Ideal.isUnit_of_sub_one_mem_jacobson_bot` gives the second clause for a single element.
What is added here is the ideal-level statement the tag asserts. The quantifier over `y` in
Mathlib's version is what makes the ideal form fall out: an ideal absorbs multiplication, so
testing `1 + x` for `x ∈ I` already tests `1 + xy` for every `y`.

The Jacobson radical is spelled `Ring.jacobson R`, which `Ideal.jacobson_bot` identifies with
`Ideal.jacobson (⊥ : Ideal R)`; the lemmas cited above are stated in the latter form, so both
proofs below start by moving between the two.
-/

@[expose] public section

variable {R : Type*} [CommRing R]

namespace Ideal

/-- **Stacks 0AME**, (1) ⇔ (2): an ideal is contained in the Jacobson radical if and only if
every element of `1 + I` is a unit.

Forwards is `Ideal.mem_jacobson_bot` at `y = 1`. Backwards uses that `I` is an ideal: to place
`x ∈ I` in the radical one must invert `1 + x * y` for every `y`, and `x * y` is again in `I`. -/
@[stacks 0AME "(1) ⇔ (2)"]
theorem le_ringJacobson_iff_isUnit_one_add (I : Ideal R) :
    I ≤ Ring.jacobson R ↔ ∀ x ∈ I, IsUnit (1 + x) := by
  rw [← Ideal.jacobson_bot]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ Ideal.mem_jacobson_bot.2 fun y ↦ ?_⟩
  · simpa [add_comm] using (Ideal.mem_jacobson_bot.1 (h hx)) 1
  · simpa [add_comm] using h _ (I.mul_mem_right y hx)

end Ideal
