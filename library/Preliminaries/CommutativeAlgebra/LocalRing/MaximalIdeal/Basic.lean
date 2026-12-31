/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/RingTheory/LocalRing/MaximalIdeal/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.Maximal
public import Preliminaries.Tags.StacksAttribute

/-!
# Characterizations of local rings

## Main results

* `IsLocalRing.maximal_ideal_unique`: a local ring has exactly one maximal ideal.
* `isLocalRing_iff_exists_maximal_isUnit`: a ring is local if and only if all elements outside some
  maximal ideal are units.

## References

* [Stacks Project, Tag 00E9](https://stacks.math.columbia.edu/tag/00E9)
-/

@[expose] public section

add_to_stacks 07BI
  IsLocalRing.maximal_ideal_unique

open IsLocalRing

/-- A ring is local if and only if it has a maximal ideal such that every element outside it is a
unit. -/
@[stacks 00E9 "(1) ⇔ (3)"]
theorem isLocalRing_iff_exists_maximal_isUnit {R : Type*} [CommSemiring R] :
    IsLocalRing R ↔ ∃ m : Ideal R, m.IsMaximal ∧ ∀ x : R, x ∉ m → IsUnit x := by
  refine ⟨fun _ ↦ ⟨maximalIdeal R, maximalIdeal.isMaximal R, fun _ h ↦ notMem_maximalIdeal.1 h⟩,
    fun ⟨m, hm, h⟩ ↦ have := hm.nontrivial; of_nonunits_add fun a b ha hb hu ↦ ?_⟩
  refine hm.ne_top (m.eq_top_of_isUnit_mem (m.add_mem ?_ ?_) hu) <;> by_contra hc <;> simp_all
