/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/MaximalPointDrop.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober
public import Preliminaries.Topology.Dimension.Krull

/-!
# The dimension drops at a maximal point of a closed subset

Let `W` be a closed subset of a topological space `T` and let `x` be a point of `W` which is
*maximal in `W`* for specialization: no point of `W` other than `x` specializes to `x`. If `x` is
*not* maximal in `T`, so that some other point `z` of `T` specializes to `x`, then the local
dimension of `W` at `x` is strictly smaller than the local dimension of `T` at `x`.

The reason is that near `x` the set `W` is contained in `closure {x}`: in a Noetherian
neighbourhood of `x` only finitely many irreducible pieces of `W` occur, and each of them whose
closure contains `x` is `closure {x}` by maximality. The point `z` lies in every neighbourhood
of `x`, so `closure {z}` meets that neighbourhood in an irreducible set strictly larger than
`W`, and every chain of irreducible closed subsets of `W` extends by one step along it.

Dually, at a point maximal in the whole of `T` the local dimension of a closed subset containing
it equals the local dimension of `T`, because such a point has a whole neighbourhood inside its
own closure.

## Main results

* `IsPreirreducible.inter_of_isOpen`: the intersection of a preirreducible set with an open set
  is preirreducible.
* `exists_specializes_forall_specializes_imp_eq`: every point of a closed set is a
  specialization of a point of that set which is maximal in it.

## Implementation notes

Maximality for specialization is written out as `∀ y ∈ W, y ⤳ x → y = x` rather than through
`closure {x} ∈ irreducibleComponents W`, which would force every statement through a subtype
coercion; on a quasi-sober `T₀` space the two agree. This matches the convention of
`SchemeTheory.MorphismsOfSchemes.FibreDimension.LocallyPrincipal`.

The decomposition of a closed set into finitely many irreducible pieces is taken inside the
Noetherian subspace and pushed forward along `Subtype.val`, which preserves irreducibility but
not closedness; closures are taken afterwards, which is harmless because the generic point of
the closure of a subset of `W` still lies in `W`.

The irreducible set along which the chain is extended is produced abstractly, by an `obtain`
listing exactly the four properties of `closure {z} ∩ V` that the argument uses; this keeps the
subsequent rewriting away from the intersection's definitional unfolding.
-/

@[expose] public section

open TopologicalSpace

universe u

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

/-- Every point of a closed subset of a quasi-sober `T₀` space is a specialization of a point of
that subset which is maximal in it for specialization, namely of the generic point of the
irreducible component of the subset through it. -/
public theorem exists_specializes_forall_specializes_imp_eq [QuasiSober T] [T0Space T]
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

end
