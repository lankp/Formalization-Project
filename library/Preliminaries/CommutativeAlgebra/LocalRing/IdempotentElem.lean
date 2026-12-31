/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalRing/IdempotentElem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Idempotents of a local ring

## Main results

* `IsLocalRing.isIdempotentElem_eq_zero_or_one`: the only idempotents of a local ring are `0` and
  `1`.
-/

@[expose] public section

namespace IsLocalRing

/-- In a local ring the only idempotents are `0` and `1`: an idempotent unit is `1`, and if
`1 - e` is a unit then `e = 0`. -/
theorem isIdempotentElem_eq_zero_or_one {R : Type*} [CommRing R] [IsLocalRing R] {e : R}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with h | h
  · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit h).mp he)
  · exact Or.inl (sub_eq_self.mp ((IsIdempotentElem.iff_eq_one_of_isUnit h).mp he.one_sub))

end IsLocalRing
