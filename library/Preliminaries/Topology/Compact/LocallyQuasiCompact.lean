/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/Topology/Compact/LocallyQuasiCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.Compactness.Compact
import Preliminaries.Tags.StacksAttribute

/-!
# Locally quasi-compact spaces

A space is locally quasi-compact if every point has a fundamental system of quasi-compact
neighbourhoods; this is Mathlib's `LocallyCompactSpace`.

## Main results

* `IsOpenMap.hasBasis_nhds_isOpen_isCompact`: a continuous open surjection preserves the existence
  of fundamental systems of quasi-compact open neighbourhoods.

## References

* [Stacks Project, Tag 0068](https://stacks.math.columbia.edu/tag/0068)
-/

@[expose] public section

add_to_stacks 0068 "a locally quasi-compact space" LocallyCompactSpace

/-- Let `f : X → Y` be a continuous open surjection. If the quasi-compact open neighbourhoods of
each point of `X` form a fundamental system, so do those of each point of `Y`. -/
theorem IsOpenMap.hasBasis_nhds_isOpen_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hopen : IsOpenMap f) (hcont : Continuous f)
    (hsurj : Function.Surjective f)
    (hbasis : ∀ x : X, (nhds x).HasBasis (fun U : Set X ↦ IsOpen U ∧ IsCompact U ∧ x ∈ U) id)
    (y : Y) :
    (nhds y).HasBasis (fun V : Set Y ↦ IsOpen V ∧ IsCompact V ∧ y ∈ V) id := by
  obtain ⟨x, rfl⟩ := hsurj y
  have himage := (hbasis x).map f
  rw [hopen.map_nhds_eq hcont.continuousAt] at himage
  refine himage.to_hasBasis' ?_ ?_
  · rintro U ⟨hU, hUc, hxU⟩
    exact ⟨f '' U, ⟨hopen U hU, hUc.image hcont, ⟨x, hxU, rfl⟩⟩, Set.Subset.rfl⟩
  · rintro V ⟨hV, -, hxV⟩
    exact hV.mem_nhds hxV
