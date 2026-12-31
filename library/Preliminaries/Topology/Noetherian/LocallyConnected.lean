/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Noetherian/LocallyConnected.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.Separation.Connected
public import Preliminaries.Topology.Dimension.DimensionFunctionCatenary
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Locally Noetherian spaces are locally connected

## Main results

* `TopologicalSpace.NoetherianSpace.finite_connectedComponents`: a Noetherian space has finitely
  many connected components.
* `TopologicalSpace.isClopen_connectedComponent_of_finite_connectedComponents`: if a space has
  finitely many connected components, they are open and closed.
* `TopologicalSpace.IsLocallyNoetherianSpace.locallyConnectedSpace`: a locally Noetherian space is
  locally connected.

## References

* [Stacks Project, Tag 04MF](https://stacks.math.columbia.edu/tag/04MF)
-/

@[expose] public section

open TopologicalSpace Topology

namespace TopologicalSpace

variable {α : Type*} [TopologicalSpace α]

/-- A Noetherian topological space has finitely many connected components. -/
lemma NoetherianSpace.finite_connectedComponents
    (α : Type*) [TopologicalSpace α] [NoetherianSpace α] :
    Finite (ConnectedComponents α) := by
  have : Finite ↑(irreducibleComponents α) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  refine Finite.of_surjective
      (fun I : ↑(irreducibleComponents α) ↦ ConnectedComponents.mk I.property.1.nonempty.some)
      fun c ↦ ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨I, hI, hxI⟩ : x ∈ ⋃₀ irreducibleComponents α := by
    rw [sUnion_irreducibleComponents]
    trivial
  refine ⟨⟨I, hI⟩, ?_⟩
  rw [ConnectedComponents.coe_eq_coe']
  exact hI.1.isConnected.subset_connectedComponent hxI hI.1.nonempty.some_mem

/-- The connected components of a space are open and closed if there are finitely many. -/
lemma isClopen_connectedComponent_of_finite_connectedComponents
    [Finite (ConnectedComponents α)] (x : α) : IsClopen (connectedComponent x) :=
  ⟨isClosed_connectedComponent, ConnectedComponents.discreteTopology_iff.mp inferInstance x⟩

/-- A point `x` with an open Noetherian neighbourhood `W` has a connected open neighbourhood in each
open neighbourhood `U`. -/
@[ega "I 6.1.9" "partial"]
lemma exists_isConnected_isOpen_subset_of_noetherian
    (x : α) (U : Set α) (hU : IsOpen U) (hxU : x ∈ U)
    (W : Set α) (hW : IsOpen W) (hxW : x ∈ W) [NoetherianSpace W] :
    ∃ V : Set α, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V := by
  set WU : Set α := W ∩ U
  have hxWU : x ∈ WU := ⟨hxW, hxU⟩
  have : NoetherianSpace WU := NoetherianSpace.inter_of_left W U
  have : Finite (ConnectedComponents WU) := NoetherianSpace.finite_connectedComponents WU
  set x' : WU := ⟨x, hxWU⟩
  have hClopen : IsClopen (connectedComponent x') :=
    isClopen_connectedComponent_of_finite_connectedComponents x'
  refine ⟨Subtype.val '' connectedComponent x', ?_, hClopen.2.trans (hW.inter hU),
    ⟨x', mem_connectedComponent, rfl⟩,
    ⟨⟨x, x', mem_connectedComponent, rfl⟩,
      (isConnected_connectedComponent (x := x')).2.image _
        continuous_subtype_val.continuousOn⟩⟩
  rintro y ⟨⟨z, _, hzU⟩, _, rfl⟩
  exact hzU

/-- A locally Noetherian space is locally connected. -/
@[stacks 04MF, ega "I 6.1.9", sga "3 X 7.0" "local connectedness", sga "4 VI 2.18" "special case"]
theorem IsLocallyNoetherianSpace.locallyConnectedSpace
    (α : Type*) [TopologicalSpace α] (hα : IsLocallyNoetherianSpace α) :
    LocallyConnectedSpace α := by
  refine ⟨fun x ↦ ?_⟩
  rw [Filter.hasBasis_iff]
  intro t
  refine ⟨fun ht ↦ ?_, fun ⟨V, ⟨hV, hxV, _⟩, hVt⟩ ↦
    Filter.mem_of_superset (hV.mem_nhds hxV) hVt⟩
  rw [mem_nhds_iff] at ht
  obtain ⟨U, hUt, hU, hxU⟩ := ht
  obtain ⟨W, hW, hxW, _⟩ := hα x
  obtain ⟨V, hVU, hVopen, hxV, hVconn⟩ :=
    exists_isConnected_isOpen_subset_of_noetherian x U hU hxU W hW hxW
  exact ⟨V, ⟨hVopen, hxV, hVconn⟩, hVU.trans hUt⟩

end TopologicalSpace
