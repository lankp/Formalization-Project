/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Spectral/ProfiniteCharacterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Spectral.Basic

/-!
# Spectral spaces whose quasi-compact opens are closed

## Main results

* `totallySeparatedSpace_of_isClosed_of_isCompact`: a spectral space whose quasi-compact opens are
  closed is totally separated.
* `t2Space_of_qcOpen_isClosed`: it is Hausdorff.

## References

* [Stacks Project, Tag 0905](https://stacks.math.columbia.edu/tag/0905)
-/

@[expose] public section

open Topology

variable {X : Type*} [TopologicalSpace X]

/-- A spectral space whose quasi-compact opens are closed is totally separated. -/
theorem totallySeparatedSpace_of_isClosed_of_isCompact [SpectralSpace X]
    (h : ∀ U : Set X, IsOpen U → IsCompact U → IsClosed U) : TotallySeparatedSpace X := by
  suffices ZeroDimensionalSpace X from inferInstance
  refine .of_isTopologicalBasis (u := {s | IsClopen s}) (fun _ hs ↦ hs) <|
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hU ↦ hU.isOpen) fun x U hx hU ↦ ?_
  obtain ⟨V, ⟨hV, hVc⟩, hxV, hVU⟩ :=
    PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hx hU
  exact ⟨V, ⟨h V hV hVc, hV⟩, hxV, hVU⟩

/-- A spectral space whose quasi-compact opens are closed is Hausdorff. -/
theorem t2Space_of_qcOpen_isClosed [SpectralSpace X]
    (h : ∀ U : Set X, IsOpen U → IsCompact U → IsClosed U) :
    T2Space X :=
  have : TotallySeparatedSpace X := totallySeparatedSpace_of_isClosed_of_isCompact h
  inferInstance
