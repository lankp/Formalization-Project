/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Constructible/IrreducibleMeet.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; the proofs; the results on constructible sets.
-/
module

public import Mathlib.Topology.Constructible
public import Mathlib.Topology.Sober
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Constructible sets and irreducible subsets

A constructible set `E` contains a nonempty open part of an irreducible subset `Z`, or it misses
one.

## Main results

* `IsIrreducible.exists_subset_of_subset_iUnion`: an irreducible subset of a finite union of closed
  sets is contained in one of them.
* `Topology.IsConstructible.exists_isOpen_inter_subset_or_disjoint`: the alternative for a
  constructible set and an irreducible set.
* `Topology.IsConstructible.exists_isOpen_inter_closure_singleton_subset`: a constructible set
  contains a neighbourhood of each of its points in the closure of the point.
-/

@[expose] public section

open Topology

variable {X : Type*} [TopologicalSpace X]

/-- An irreducible subset of a finite union of closed sets is contained in one of them. -/
@[ega "0 2.1.7" "more general"]
lemma IsIrreducible.exists_subset_of_subset_iUnion {ι : Type*} [Finite ι] {Z : Set X}
    (hZ : IsIrreducible Z) (F : ι → Set X) (hF : ∀ i, IsClosed (F i)) (h : Z ⊆ ⋃ i, F i) :
    ∃ i, Z ⊆ F i := by
  have := isIrreducible_iff_sUnion_isClosed.mp hZ (Set.finite_range F).toFinset
  simpa [hF, h] using this

namespace Topology.IsConstructible

/-- A constructible set contains a nonempty open part of an irreducible set `Z`, or it misses one.
-/
theorem exists_isOpen_inter_subset_or_disjoint {E Z : Set X} (hE : IsConstructible E)
    (hZ : IsIrreducible Z) :
    ∃ U, IsOpen U ∧ (U ∩ Z).Nonempty ∧ (U ∩ Z ⊆ E ∨ Disjoint (U ∩ Z) E) := by
  induction hE using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    by_cases h : (U ∩ Z).Nonempty
    · exact ⟨U, hU, h, .inl Set.inter_subset_left⟩
    · refine ⟨Set.univ, isOpen_univ, by simpa using hZ.nonempty, .inr ?_⟩
      rwa [Set.univ_inter, Set.disjoint_iff_inter_eq_empty, Set.inter_comm,
        ← Set.not_nonempty_iff_eq_empty]
  | union s _ t _ hs ht =>
    obtain ⟨U, hU, hUZ, hs | hs⟩ := hs
    · exact ⟨U, hU, hUZ, .inl (hs.trans Set.subset_union_left)⟩
    obtain ⟨V, hV, hVZ, ht | ht⟩ := ht
    · exact ⟨V, hV, hVZ, .inl (ht.trans Set.subset_union_right)⟩
    refine ⟨U ∩ V, hU.inter hV, ?_,
      .inr (Set.disjoint_union_right.mpr ⟨hs.mono_left ?_, ht.mono_left ?_⟩)⟩
    · rw [Set.inter_comm] at hUZ hVZ ⊢
      exact hZ.isPreirreducible U V hU hV hUZ hVZ
    · exact Set.inter_subset_inter_left Z Set.inter_subset_left
    · exact Set.inter_subset_inter_left Z Set.inter_subset_right
  | compl s _ hs =>
    obtain ⟨U, hU, hUZ, hs⟩ := hs
    exact ⟨U, hU, hUZ, hs.symm.imp Set.subset_compl_iff_disjoint_right.mpr
      Set.disjoint_compl_right_iff_subset.mpr⟩

/-- Every point of a constructible set has an open neighbourhood whose intersection with the closure
of the point lies in the set. -/
@[stacks 005K "constructible case, (3) ⇒ (1)"]
theorem exists_isOpen_inter_closure_singleton_subset {s : Set X} (hs : IsConstructible s) {x : X}
    (hx : x ∈ s) : ∃ U, IsOpen U ∧ x ∈ U ∧ U ∩ closure {x} ⊆ s := by
  obtain ⟨U, hU, ⟨y, hyU, hy⟩, h⟩ :=
    hs.exists_isOpen_inter_subset_or_disjoint (isIrreducible_singleton (x := x)).closure
  have hxU : x ∈ U := (specializes_iff_mem_closure.mpr hy).mem_open hU hyU
  exact ⟨U, hU, hxU, h.resolve_right fun h ↦ Set.disjoint_left.mp h ⟨hxU, subset_closure rfl⟩ hx⟩

end Topology.IsConstructible
