/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Connected/ContractedLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.DimensionLEOne

/-!
# Points of a space of dimension at most one

## Main results

* `isClosed_singleton_or_closure_mem_irreducibleComponents`: a point of a Kolmogorov space of
  dimension at most one is closed or the generic point of an irreducible component.
-/

@[expose] public section

open Set Topology TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- A point of a Kolmogorov space of dimension at most one is closed or the generic point of an
irreducible component. -/
theorem isClosed_singleton_or_closure_mem_irreducibleComponents [T0Space X]
    (hdim : topologicalKrullDim X ≤ 1) (x : X) :
    IsClosed ({x} : Set X) ∨ closure {x} ∈ irreducibleComponents X := by
  by_cases h : closure ({x} : Set X) ∈ irreducibleComponents X
  · exact Or.inr h
  refine Or.inl (DCAG.Topology.Dimension.isClosed_singleton_of_not_irreducibleComponent_subset
    (T := closure ({x} : Set X)) hdim isClosed_closure (fun C hC hCsub ↦ h ?_)
    (subset_closure (mem_singleton x)))
  rwa [← hC.eq_of_le isIrreducible_singleton.closure hCsub]
