/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.NoetherianSpace

/-!
# Irreducible components meeting a closed subset

A nonempty proper closed subset of a connected Noetherian space meets an irreducible component
which is not contained in it.

## Main results

* `TopologicalSpace.NoetherianSpace.exists_irreducibleComponents_inter_nonempty`.
-/

public section

open TopologicalSpace

/-- In a connected Noetherian space a nonempty closed subset `T`, not the whole space, meets an
irreducible component which is not contained in it: the irreducible components which are not
contained in `T` are finitely many, so their union is closed, and it covers the space together
with `T`. -/
theorem TopologicalSpace.NoetherianSpace.exists_irreducibleComponents_inter_nonempty {X : Type*}
    [TopologicalSpace X] [NoetherianSpace X] [PreconnectedSpace X] {T : Set X} (hT : IsClosed T)
    (hne : T.Nonempty) (huniv : T ≠ Set.univ) :
    ∃ Z ∈ irreducibleComponents X, (Z ∩ T).Nonempty ∧ ¬ Z ⊆ T := by
  let T' : Set X := ⋃₀ {Z ∈ irreducibleComponents X | ¬ Z ⊆ T}
  have hT' : IsClosed T' := Set.Finite.isClosed_sUnion
    (NoetherianSpace.finite_irreducibleComponents.subset (Set.sep_subset _ _))
    fun Z hZ ↦ isClosed_of_mem_irreducibleComponents Z hZ.1
  have hcomp (x : X) : x ∈ T ∪ T' := by
    by_cases h : irreducibleComponent x ⊆ T
    · exact .inl (h mem_irreducibleComponent)
    · exact .inr ⟨_, ⟨irreducibleComponent_mem_irreducibleComponents x, h⟩,
        mem_irreducibleComponent⟩
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem T).1 huniv
  obtain ⟨y, -, hyT, Z, ⟨hZ, hZT⟩, hyZ⟩ := isPreconnected_closed_iff.1
    (isPreconnected_univ (α := X)) T T' hT hT' (fun x _ ↦ hcomp x)
    (hne.imp fun _ h ↦ ⟨trivial, h⟩) ⟨x, trivial, (hcomp x).resolve_left hx⟩
  exact ⟨Z, hZ, ⟨y, hyZ, hyT⟩, hZT⟩
