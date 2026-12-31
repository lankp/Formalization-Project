/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EmbeddedPoints/NowhereDense.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Nowhere dense closed subsets and generic points

## Main results

* `DCAG.AlgebraicGeometry.EmbeddedPoints.notMem_of_isGenericPoint_of_isNowhereDense`: a nowhere
  dense closed subset does not contain the generic point of an irreducible component of a
  Noetherian open subspace.
* `DCAG.AlgebraicGeometry.EmbeddedPoints.isNowhereDense_closure_singleton`: the closure of a point
  that is not the generic point of an irreducible component is nowhere dense.
* `DCAG.AlgebraicGeometry.EmbeddedPoints.isNowhereDense_setOf_mem_closure_singleton`: the same in a
  closed subspace.

## References

* [Stacks Project, Tag 02OL](https://stacks.math.columbia.edu/tag/02OL)
* [Stacks Project, Tag 03HN](https://stacks.math.columbia.edu/tag/03HN)
-/

@[expose] public section

open TopologicalSpace

namespace DCAG.AlgebraicGeometry.EmbeddedPoints

/-- An open embedding sends the generic point of an irreducible component of a Noetherian space
outside every nowhere dense closed subset of the target. -/
@[ega "0 2.1.4" "special case"]
lemma notMem_of_isGenericPoint_of_isNowhereDense
    {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (e : T → S) (he : Topology.IsOpenEmbedding e) [NoetherianSpace T]
    {A : Set S} (hAclosed : IsClosed A) (hAND : IsNowhereDense A)
    {Z : Set T} (hZ : Z ∈ irreducibleComponents T)
    {y : T} (hy : IsGenericPoint y Z) : e y ∉ A := by
  intro hey
  have hZsub : Z ⊆ e ⁻¹' A := by
    rw [← hy.def]
    refine closure_minimal ?_ (hAclosed.preimage he.continuous)
    intro z hz
    simpa only [Set.mem_singleton_iff] using hz ▸ hey
  obtain ⟨o, hopen, hne, hoZ⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent Z hZ
  have hImgsub : e '' o ⊆ A := by
    rintro _ ⟨z, hz, rfl⟩
    exact hZsub (hoZ hz)
  obtain ⟨z, hz⟩ := hne
  have hInterior : (interior (closure A)).Nonempty :=
    ⟨e z, mem_interior.mpr ⟨e '' o, hImgsub.trans subset_closure, he.isOpenMap _ hopen, z, hz, rfl⟩⟩
  rw [IsNowhereDense] at hAND
  rw [hAND] at hInterior
  exact absurd hInterior.choose_spec (Set.notMem_empty _)

/-- The closure of a point whose closure is not an irreducible component is nowhere dense: a
point of the interior of that closure would make it maximal among the irreducible closed
subsets. -/
lemma isNowhereDense_closure_singleton {Y : Type*} [TopologicalSpace Y] (x : Y)
    (hx : ¬ closure ({x} : Set Y) ∈ irreducibleComponents Y) :
    IsNowhereDense (closure ({x} : Set Y)) := by
  rw [IsNowhereDense, closure_closure]
  refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hx ⟨isIrreducible_singleton.closure, ?_⟩
  intro C hC hsub
  have hd := (isPreirreducible_iff_subset_closure_inter_open C).mp hC.2
    (interior (closure ({x} : Set Y))) isOpen_interior
    ⟨y, hsub (interior_subset hy), hy⟩
  exact hd.trans (closure_minimal (fun _ h ↦ interior_subset h.2) isClosed_closure)

/-- In a closed subspace `S`, the trace of the closure of a point `x` of `S` is nowhere dense if `x`
is not the generic point of an irreducible component of `S`. -/
lemma isNowhereDense_setOf_mem_closure_singleton {Y : Type*} [TopologicalSpace Y] (S : Set Y)
    (hS : IsClosed S) {x : Y} (hx : x ∈ S)
    (hng : ¬ ∃ Z ∈ irreducibleComponents S, IsGenericPoint x (Subtype.val '' Z)) :
    IsNowhereDense {y : S | (y : Y) ∈ closure ({x} : Set Y)} := by
  have hc : closure ({(⟨x, hx⟩ : S)} : Set S) = {y : S | (y : Y) ∈ closure ({x} : Set Y)} := by
    ext y
    rw [closure_subtype, Set.image_singleton, Set.mem_ofPred_eq]
  rw [← hc]
  refine isNowhereDense_closure_singleton _ fun h ↦ hng ⟨_, h, ?_⟩
  refine isGenericPoint_def.mpr ?_
  have he := hS.isClosedEmbedding_subtypeVal.isClosedMap.closure_image_eq_of_continuous
    continuous_subtype_val ({(⟨x, hx⟩ : S)} : Set S)
  simpa only [Set.image_singleton] using he

end DCAG.AlgebraicGeometry.EmbeddedPoints

end
