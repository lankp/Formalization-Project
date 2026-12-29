/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Connected/ContractedLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober
public import Preliminaries.Topology.Dimension.DimensionLEOne

/-!
# The fibres of a contraction are determined by its contracted locus

Let `X` be a Noetherian sober `T₀` space in which every point is closed or the generic point of
an irreducible component (as for a scheme of dimension one), and let `f : X → Y` be a continuous
closed map whose fibres are preconnected. Call the union of the irreducible components of `X` on
which `f` is constant the *contracted locus* of `f`. Then two distinct points of `X` have the
same image exactly when they lie in the same connected component of the contracted locus.

In particular two such maps out of `X` with the same contracted locus identify the same pairs of
points. Together with the descent of morphisms along a contraction this shows that a contraction
of a curve is determined, up to unique isomorphism, by the components it contracts.

## Main definitions

* `contractedLocus f`: the union of the irreducible components of `X` with subsingleton image.

## Main results

* `isClosed_singleton_or_closure_mem_irreducibleComponents`: in a `T₀` space of Krull dimension
  at most one every point is closed or the generic point of an irreducible component.
-/

@[expose] public section

open Set Topology TopologicalSpace

variable {X Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y']

/-- In a `T₀` space of Krull dimension at most one every point is closed or the generic point of
an irreducible component. -/
theorem isClosed_singleton_or_closure_mem_irreducibleComponents [T0Space X]
    (hdim : topologicalKrullDim X ≤ 1) (x : X) :
    IsClosed ({x} : Set X) ∨ closure {x} ∈ irreducibleComponents X := by
  by_cases h : closure ({x} : Set X) ∈ irreducibleComponents X
  · exact Or.inr h
  refine Or.inl (DCAG.Topology.Dimension.isClosed_singleton_of_not_irreducibleComponent_subset
    (T := closure ({x} : Set X)) hdim isClosed_closure (fun C hC hCsub ↦ h ?_)
    (subset_closure (mem_singleton x)))
  rwa [← hC.eq_of_le isIrreducible_singleton.closure hCsub]
