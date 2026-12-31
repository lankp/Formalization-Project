/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Jacobson/CounterexampleQuasiCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.Spectral.Prespectral
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Spaces that are not Jacobson

## Main results

* `exists_isLocallyClosed_singleton_not_isClosed`: a prespectral Kolmogorov space that is not
  Jacobson has a point that is locally closed and not closed.

## References

* [Stacks Project, Tag 02I7](https://stacks.math.columbia.edu/tag/02I7)
-/

@[expose] public section

open Topology

add_to_stacks 005W TopologicalSpace.IsOpenCover.jacobsonSpace_iff
add_to_ega "IV 10.3.3" TopologicalSpace.IsOpenCover.jacobsonSpace_iff
add_to_ega "IV 10.3.2" "special case" TopologicalSpace.IsOpenCover.jacobsonSpace_iff

/-- Let `X` be a Kolmogorov space with a basis of quasi-compact opens. If `X` is not Jacobson, it
has a point `x` such that `{x}` is locally closed and not closed. -/
@[stacks 02I7, ega "IV 10.4.5.1" "sufficiency"]
theorem exists_isLocallyClosed_singleton_not_isClosed (X : Type*) [TopologicalSpace X] [T0Space X]
    (hB : PrespectralSpace X) (hJ : ¬ JacobsonSpace X) :
    ∃ x : X, ¬ IsClosed ({x} : Set X) ∧ IsLocallyClosed ({x} : Set X) := by
  rw [jacobsonSpace_iff_locallyClosed] at hJ
  push Not at hJ
  obtain ⟨_, hne, ⟨U, Z, hU, hZ, rfl⟩, h⟩ := hJ
  obtain ⟨e, heU, heZ⟩ := hne
  obtain ⟨V, ⟨hV, hVc⟩, heV, hVU⟩ := hB.isTopologicalBasis.exists_subset_of_mem_open heU hU
  have : CompactSpace V := isCompact_iff_compactSpace.mp hVc
  obtain ⟨y, hyZ, hy⟩ := (hZ.preimage_val (s := V)).exists_closed_singleton ⟨⟨e, heV⟩, heZ⟩
  refine ⟨y, fun hyc ↦ Set.eq_empty_iff_forall_notMem.mp h y ⟨⟨hVU y.2, hyZ⟩, hyc⟩, ?_⟩
  simpa using hy.isLocallyClosed.image IsInducing.subtypeVal (by simpa using hV.isLocallyClosed)
