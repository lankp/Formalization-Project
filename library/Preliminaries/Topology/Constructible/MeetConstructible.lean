/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Constructible/MeetConstructible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Constructible
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Constructible sets are retrocompact

## Main results

* `Topology.IsConstructible.isRetrocompact`: a constructible subset of a topological space is
  retrocompact.

## References

* [Stacks Project, Tag 09YH](https://stacks.math.columbia.edu/tag/09YH)
-/

@[expose] public section

open Topology

variable {X : Type*} [TopologicalSpace X]

/-- A constructible subset of a topological space is retrocompact. -/
@[stacks 09YH,
  ega "0 9.1.13" "special case",
  ega "0 9.1.4",
  ega "0 9.1.5" "partial",
  ega "IV 1.8.1" "partial",
  ega "IV 1.9.5" "(v), special case"]
theorem Topology.IsConstructible.isRetrocompact {E : Set X} (hE : IsConstructible E) :
    IsRetrocompact E := by
  induction E, hE using BooleanSubalgebra.closure_sdiff_sup_induction
    (s := {U : Set X | IsOpen U ∧ IsRetrocompact U})
    (isSublattice := ⟨fun _ hs _ ht ↦ ⟨hs.1.union ht.1, hs.2.union ht.2⟩,
      fun _ hs _ ht ↦ ⟨hs.1.inter ht.1, hs.2.inter_isOpen ht.2 ht.1⟩⟩)
    (bot_mem := ⟨isOpen_empty, .empty⟩) (top_mem := ⟨isOpen_univ, .univ⟩) with
  | sdiff U hU V hV =>
    intro W hWc hWo
    rw [Set.sdiff_eq, Set.inter_right_comm]
    exact (hU.2 hWc hWo).inter_right hV.1.isClosed_compl
  | sup s _ t _ hs ht => exact hs.union ht
