/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/RingTheory/Ideal/Maximal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.Maximal
public import Preliminaries.Tags.StacksAttribute

/-!
# Maximal ideals and nontrivial rings

## Main results

* `Ideal.IsMaximal.nontrivial`: a ring with a maximal ideal is nontrivial.
-/

@[expose] public section

add_to_stacks 00E0 "2" Ideal.exists_maximal

/-- A ring with a maximal ideal is nontrivial. -/
lemma Ideal.IsMaximal.nontrivial {R : Type*} [Semiring R] {m : Ideal R} (hm : m.IsMaximal) :
    Nontrivial R := nontrivial_of_ne 0 1 fun H ↦ hm.ne_top (m.eq_top_iff_one.2 (H ▸ m.zero_mem))
