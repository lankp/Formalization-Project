/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/Topology/NowhereDense/OpenMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Maps.Basic

/-!
# Closed nowhere dense subsets and open maps

## Main results

* `isClosedNowhereDense_preimage_of_isOpenMap`: the preimage of a closed nowhere dense subset under
  a continuous open map is closed and nowhere dense.
* `isClosedNowhereDense_preimage_iff_of_surjective_isOpenMap`: for a surjection the converse holds.

## References

* [Stacks Project, Tag 03HR](https://stacks.math.columbia.edu/tag/03HR)
-/

@[expose] public section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The preimage of a closed nowhere dense subset `T` of `Y` under a continuous open map `f : X → Y`
is closed and nowhere dense. -/
@[stacks 03HR "(1)"]
theorem isClosedNowhereDense_preimage_of_isOpenMap
    (f : X → Y) (hfc : Continuous f) (hfo : IsOpenMap f)
    (T : Set Y) (hT_closed : IsClosed T) (hT : IsNowhereDense T) :
    IsClosed (f ⁻¹' T) ∧ IsNowhereDense (f ⁻¹' T) := by
  have hT_compl := isClosed_isNowhereDense_iff_compl.mp ⟨hT_closed, hT⟩
  rw [isClosed_isNowhereDense_iff_compl]
  simpa only [Set.preimage_compl] using
    And.intro (hT_compl.1.preimage hfc) (hT_compl.2.preimage hfo)

/-- For a surjective continuous open map `f : X → Y`, a subset `T` of `Y` is closed and nowhere
dense if and only if its preimage is. -/
@[stacks 03HR "(2)"]
theorem isClosedNowhereDense_preimage_iff_of_surjective_isOpenMap
    (f : X → Y) (hfc : Continuous f) (hfo : IsOpenMap f) (hfs : Function.Surjective f)
    (T : Set Y) :
    (IsClosed T ∧ IsNowhereDense T) ↔
      (IsClosed (f ⁻¹' T) ∧ IsNowhereDense (f ⁻¹' T)) := by
  refine ⟨fun hT ↦ isClosedNowhereDense_preimage_of_isOpenMap f hfc hfo T hT.1 hT.2,
    fun hT ↦ ?_⟩
  rw [isClosed_isNowhereDense_iff_compl] at hT ⊢
  simp only [← Set.preimage_compl] at hT
  refine ⟨(hfo.isQuotientMap hfc hfs).isCoinducing.isOpen_preimage.mp hT.1, ?_⟩
  simpa only [hfs.image_preimage] using hfs.denseRange.dense_image hfc hT.2
