/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/MaximalPointDrop.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sober

/-!
# Points of a closed subset that are maximal for specialization

## Main results

* `exists_specializes_forall_specializes_imp_eq`: every point of a closed set is a specialization of
  a point of that set which is maximal in it.
-/

@[expose] public section

open TopologicalSpace

variable {T : Type*} [TopologicalSpace T]

/-- The intersection of a preirreducible set with an open set is preirreducible: two open sets
meeting the intersection meet it simultaneously, because their intersections with the open set
meet the preirreducible set. -/
public theorem IsPreirreducible.inter_of_isOpen {C V : Set T} (hC : IsPreirreducible C)
    (hV : IsOpen V) : IsPreirreducible (C ∩ V) := by
  rintro u v hu hv ⟨a, ⟨haC, haV⟩, hau⟩ ⟨b, ⟨hbC, hbV⟩, hbv⟩
  obtain ⟨p, hpC, hp⟩ := hC (V ∩ u) (V ∩ v) (hV.inter hu) (hV.inter hv)
    ⟨a, haC, haV, hau⟩ ⟨b, hbC, hbV, hbv⟩
  exact ⟨p, ⟨hpC, hp.1.1⟩, hp.1.2, hp.2.2⟩

/-- Every point of a closed subset `W` of a quasi-sober `T₀` space is a specialization of a point of
`W` that is maximal in `W` for specialization. -/
theorem exists_specializes_forall_specializes_imp_eq [QuasiSober T] [T0Space T]
    {W : Set T} (hW : IsClosed W) {y : T} (hy : y ∈ W) :
    ∃ ξ ∈ W, ξ ⤳ y ∧ ∀ w ∈ W, w ⤳ ξ → w = ξ := by
  have : QuasiSober ↥W := hW.isClosedEmbedding_subtypeVal.quasiSober
  have hZirr : IsIrreducible (irreducibleComponent (⟨y, hy⟩ : ↥W)) :=
    isIrreducible_irreducibleComponent
  have hζZ : closure {hZirr.genericPoint} = irreducibleComponent (⟨y, hy⟩ : ↥W) :=
    hZirr.closure_genericPoint isClosed_irreducibleComponent
  refine ⟨(hZirr.genericPoint : T), hZirr.genericPoint.2, ?_, ?_⟩
  · exact (specializes_iff_mem_closure.mpr
      (hζZ ▸ mem_irreducibleComponent)).map continuous_subtype_val
  · intro w hw hwζ
    have hw' : (⟨w, hw⟩ : ↥W) ⤳ hZirr.genericPoint :=
      Topology.IsInducing.subtypeVal.specializes_iff.mp hwζ
    have hsub : irreducibleComponent (⟨y, hy⟩ : ↥W) ⊆ closure {(⟨w, hw⟩ : ↥W)} :=
      hζZ ▸ specializes_iff_closure_subset.mp hw'
    have heq : closure {(⟨w, hw⟩ : ↥W)} = irreducibleComponent (⟨y, hy⟩ : ↥W) :=
      Set.Subset.antisymm
        ((irreducibleComponent_mem_irreducibleComponents (⟨y, hy⟩ : ↥W)).2
          isIrreducible_singleton.closure hsub) hsub
    have hback : hZirr.genericPoint ⤳ (⟨w, hw⟩ : ↥W) :=
      specializes_iff_mem_closure.mpr (by rw [hζZ, ← heq]; exact subset_closure rfl)
    exact congrArg Subtype.val (hw'.antisymm hback).eq
