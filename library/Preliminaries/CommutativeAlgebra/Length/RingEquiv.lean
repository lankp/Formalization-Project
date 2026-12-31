/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Length/RingEquiv.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Length along a ring equivalence

A ring equivalence `e : R ≃+* S`, which moves the base ring, preserves the length of a ring over
itself and of its quotients.

## Main results

* `Module.quotient_length_eq_of_ringEquiv`: the same for the quotients by an ideal and its image.
-/

@[expose] public section

namespace Module

/-- The length of a quotient is invariant under a ring equivalence, the ideal being carried over
by the equivalence. -/
public theorem quotient_length_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) :
    Module.length R (R ⧸ I) = Module.length S (S ⧸ I.map e.toRingHom) := by
  let eQ := Ideal.quotientEquiv I (I.map e.toRingHom) e rfl
  let : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let f : (R ⧸ I) →ₛₗ[e.toRingHom] (S ⧸ I.map e.toRingHom) :=
    { toFun := eQ
      map_add' := eQ.map_add
      map_smul' := by
        intro a z
        change eQ (Ideal.Quotient.mk I a * z) =
          Ideal.Quotient.mk (I.map e.toRingHom) (e a) * eQ z
        rw [map_mul]
        rfl }
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso
      (Submodule.orderIsoMapComapOfBijective f eQ.bijective)]

end Module

end
