/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Noetherian/OpenViaIrreducibleClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; the proofs.
-/
module

public import Mathlib.Topology.NoetherianSpace
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Open subsets of a Noetherian space and irreducible closed subsets

## Main results

* `Topology.isOpen_iff_inter_irreducible_closed`: a subset `E` of a Noetherian space is open if and
  only if, for every irreducible closed subset `Y`, the intersection `E ∩ Y` is empty or contains a
  nonempty open subset of `Y`.

## References

* [Stacks Project, Tag 0541](https://stacks.math.columbia.edu/tag/0541)
-/

@[expose] public section

open Set TopologicalSpace

namespace Topology

variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X]

/-- Every point of a closed subset `C` of a Noetherian space lies in an irreducible closed subset
`Y` of `C` that contains `C ∩ W` for an open `W` that meets `C`. -/
lemma exists_isIrreducible_isOpen_inter_subset {C : Set X} (hC : IsClosed C) {x : X} (hx : x ∈ C) :
    ∃ Y W : Set X, IsClosed Y ∧ IsIrreducible Y ∧ x ∈ Y ∧ Y ⊆ C ∧
      IsOpen W ∧ (C ∩ W).Nonempty ∧ C ∩ W ⊆ Y := by
  obtain ⟨_, ⟨W, hW, rfl⟩, ⟨y, hy⟩, hWY⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent (α := C)
      _ (irreducibleComponent_mem_irreducibleComponents ⟨x, hx⟩)
  exact ⟨Subtype.val '' irreducibleComponent (⟨x, hx⟩ : C), W,
    hC.isClosedMap_subtype_val _ isClosed_irreducibleComponent,
    isIrreducible_irreducibleComponent.image _ continuous_subtype_val.continuousOn,
    ⟨_, mem_irreducibleComponent, rfl⟩, Subtype.coe_image_subset _ _, hW, ⟨y, y.2, hy⟩,
    fun z hz ↦ ⟨⟨z, hz.1⟩, hWY hz.2, rfl⟩⟩

/-- A subset `E` of a Noetherian space is open if and only if, for every irreducible closed subset
`Y`, the intersection `E ∩ Y` is empty or contains a nonempty open subset of `Y`. -/
@[stacks 0541, ega "0 9.2.6"]
theorem isOpen_iff_inter_irreducible_closed (E : Set X) :
    IsOpen E ↔ ∀ Y : Set X, IsClosed Y → IsIrreducible Y →
      E ∩ Y = ∅ ∨ ∃ V : Set X, IsOpen V ∧ (V ∩ Y).Nonempty ∧ V ∩ Y ⊆ E := by
  refine ⟨fun hE Y _ _ ↦ (eq_empty_or_nonempty (E ∩ Y)).imp_right fun h ↦
    ⟨E, hE, h, inter_subset_left⟩, fun H ↦ ?_⟩
  rw [← isClosed_compl_iff, ← closure_subset_iff_isClosed]
  intro x hxC hxE
  obtain ⟨Y, W, hYc, hY, hxY, hYC, hW, ⟨y, hyC, hyW⟩, hWY⟩ :=
    exists_isIrreducible_isOpen_inter_subset isClosed_closure hxC
  obtain ⟨V, hV, hVY, hVE⟩ := (H Y hYc hY).resolve_left (Set.Nonempty.ne_empty ⟨x, hxE, hxY⟩)
  obtain ⟨z, hzY, hzV, hzW⟩ := hY.2 V W hV hW (inter_comm V Y ▸ hVY) ⟨y, hWY ⟨hyC, hyW⟩, hyW⟩
  obtain ⟨w, ⟨hwV, hwW⟩, hwE⟩ := mem_closure_iff.mp (hYC hzY) _ (hV.inter hW) ⟨hzV, hzW⟩
  exact hwE (hVE ⟨hwV, hWY ⟨subset_closure hwE, hwW⟩⟩)

end Topology
