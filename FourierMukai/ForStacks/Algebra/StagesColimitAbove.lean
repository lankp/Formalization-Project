/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Order.Directed
public import StacksFrontier.AlgebraicGeometry.Spaces.Limits.SectionsColimitDescent

/-!
# Filtered colimits over the stages above a stage

The filtered colimit of a directed system is also the filtered colimit of its stages above a given
stage.

## Main results

* `Stacks.IsStagesColimit.above`: the colimit over the stages above `i`.

## Tags

filtered colimit
-/

public section

namespace Stacks

variable {J : Type*} [Preorder J]

/-- The elements above an element of a directed preorder are directed. -/
theorem isDirectedOrder_above [IsDirectedOrder J] (i : J) : IsDirectedOrder {j // i ≤ j} :=
  ⟨fun a b ↦
    let ⟨c, hac, hbc⟩ := exists_ge_ge a.1 b.1
    ⟨⟨c, a.2.trans hac⟩, hac, hbc⟩⟩

/-- A filtered colimit is the colimit of the stages above a given stage. -/
theorem IsStagesColimit.above [IsDirectedOrder J] {G : J → Type*} {T : Type*}
    {t : ∀ i j, i ≤ j → G i → G j} {ι : ∀ i, G i → T} (h : IsStagesColimit t ι) (i : J) :
    IsStagesColimit (fun (j k : {j // i ≤ j}) (hjk : j ≤ k) ↦ t j k hjk) (fun j ↦ ι j) where
  ι_trans j k hjk := h.ι_trans j k hjk
  exists_stage x := by
    obtain ⟨j, s, rfl⟩ := h.exists_stage x
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨⟨k, hik⟩, t j k hjk s, h.ι_trans j k hjk s⟩
  exists_trans_eq j s s' hs := by
    obtain ⟨k, hjk, hk⟩ := h.exists_trans_eq j s s' hs
    exact ⟨⟨k, j.2.trans hjk⟩, hjk, hk⟩

end Stacks
