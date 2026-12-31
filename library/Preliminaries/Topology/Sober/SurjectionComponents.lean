/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sober/SurjectionComponents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Irreducible

/-!
# Irreducible components and surjections

## Main results

* `ncard_irreducibleComponents_le_of_surjective`: if `X → Y` is a continuous surjection and `X` has
  finitely many irreducible components, then `Y` has at most as many.

## References

* [Stacks Project, Tag 0GM2](https://stacks.math.columbia.edu/tag/0GM2)
-/

@[expose] public section

open Set

/-- Let `f : X → Y` be a continuous surjection from a space with finitely many irreducible
components. Every irreducible component of `Y` is the closure of the image of one of `X`. -/
lemma exists_mem_irreducibleComponents_eq_closure_image
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (hsurj : Function.Surjective f)
    (hX : (irreducibleComponents X).Finite)
    (T : Set Y) (hT : T ∈ irreducibleComponents Y) :
    ∃ S ∈ irreducibleComponents X, T = closure (f '' S) := by
  classical
  obtain ⟨hT_irr, hT_max⟩ := hT
  have hfin : ((fun S ↦ closure (f '' S)) '' irreducibleComponents X).Finite := hX.image _
  have hT_subset : T ⊆ ⋃₀ (hfin.toFinset : Set (Set Y)) := by
    intro y _
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨closure (f '' irreducibleComponent x), ?_,
      subset_closure ⟨x, mem_irreducibleComponent, rfl⟩⟩
    rw [Finset.mem_coe, hfin.mem_toFinset]
    exact ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x, rfl⟩
  obtain ⟨Z, hZmem, hTZ⟩ :=
    isIrreducible_iff_sUnion_isClosed.mp hT_irr hfin.toFinset
      (fun Z hZ ↦ by
        rw [hfin.mem_toFinset] at hZ
        obtain ⟨S, _, rfl⟩ := hZ
        exact isClosed_closure)
      hT_subset
  rw [hfin.mem_toFinset] at hZmem
  obtain ⟨S, hS, rfl⟩ := hZmem
  exact ⟨S, hS, le_antisymm hTZ (hT_max (hS.1.image f hf.continuousOn).closure hTZ)⟩

/-- Let `f : X → Y` be a continuous surjection. If `X` has finitely many irreducible components,
then `Y` has finitely many, and at most as many as `X`. -/
@[stacks 0GM2]
theorem ncard_irreducibleComponents_le_of_surjective
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hX : (irreducibleComponents X).Finite) :
    (irreducibleComponents Y).Finite ∧
      (irreducibleComponents Y).ncard ≤ (irreducibleComponents X).ncard := by
  have hsub : irreducibleComponents Y ⊆
      (fun S ↦ closure (f '' S)) '' irreducibleComponents X := fun T hT ↦ by
    obtain ⟨S, hS, hTS⟩ :=
      exists_mem_irreducibleComponents_eq_closure_image f hf_cont hf_surj hX T hT
    exact ⟨S, hS, hTS.symm⟩
  exact ⟨(hX.image _).subset hsub,
    (Set.ncard_le_ncard hsub (hX.image _)).trans (Set.ncard_image_le hX)⟩
