/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/Idempotent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Localization at an idempotent

## Main results

* `IsLocalization.Away.algebraMap_eq_one_of_isIdempotentElem`: an idempotent becomes `1` in the
  localization away from it.
-/

public section

/-- In a localization away from an idempotent `e` the image of `e` is `1`. -/
theorem IsLocalization.Away.algebraMap_eq_one_of_isIdempotentElem {S T : Type*} [CommRing S]
    [CommRing T] [Algebra S T] {e : S} (he : IsIdempotentElem e) [IsLocalization.Away e T] :
    algebraMap S T e = 1 :=
  (IsLocalization.Away.algebraMap_isUnit e).mul_eq_left.mp (by rw [← map_mul, he])
