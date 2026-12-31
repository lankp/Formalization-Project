/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Spectral/ConstructiblyClosedStable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; the proofs.
-/
module

public import Preliminaries.Topology.Spectral.ConstructibleTopology
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Constructibly closed sets and specialization

Every point of the closure of a constructibly closed subset `E` of a spectral space is a
specialization of a point of `E`.

## Main results

* `nonempty_iInter_inter_of_isClosed_constructibleTopology`: quasi-compact opens that form a
  directed family and meet a constructibly closed set have a common point in it.
* `exists_specializes_of_mem_closure_of_isClosed_constructibleTopology`: a point of the closure of
  `E` is a specialization of a point of `E`.
* `isClosed_of_isClosed_constructibleTopology_of_stableUnderSpecialization`: if `E` is stable under
  specialization, it is closed.

## References

* [Stacks Project, Tag 0903](https://stacks.math.columbia.edu/tag/0903)
-/

@[expose] public section

open Topology TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [SpectralSpace X] {E : Set X}

/-- Let `U` be a family of quasi-compact opens of a spectral space, directed by reverse inclusion,
each of which meets the constructibly closed set `E`. Then the intersection of the family meets `E`.
-/
lemma nonempty_iInter_inter_of_isClosed_constructibleTopology {ι : Type*} [Nonempty ι]
    (U : ι → Set X) (hUo : ∀ i, IsOpen (U i)) (hUc : ∀ i, IsCompact (U i))
    (hdir : Directed (· ⊇ ·) U) (hE : IsClosed[constructibleTopology X] E)
    (hne : ∀ i, (U i ∩ E).Nonempty) : (⋂ i, U i ∩ E).Nonempty := by
  have hclosed (i : ι) : IsClosed[constructibleTopology X] (U i ∩ E) :=
    @IsClosed.inter X (U i) E (constructibleTopology X)
      ((hUc i).isClosed_constructibleTopology_of_isOpen (hUo i)) hE
  exact @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    X (constructibleTopology X) ι _ (fun i ↦ U i ∩ E)
    (fun i j ↦ (hdir i j).imp fun _ ⟨hki, hkj⟩ ↦
      ⟨Set.inter_subset_inter_left E hki, Set.inter_subset_inter_left E hkj⟩) hne
    (fun i ↦ (hclosed i).isCompact_constructibleTopology) hclosed

/-- Every point of the closure of a constructibly closed subset `E` of a spectral space is a
specialization of a point of `E`. -/
theorem exists_specializes_of_mem_closure_of_isClosed_constructibleTopology
    (hE : IsClosed[constructibleTopology X] E) {x : X} (hx : x ∈ closure E) :
    ∃ y ∈ E, y ⤳ x := by
  have hb := (PrespectralSpace.isTopologicalBasis (X := X)).nhds_hasBasis (a := x)
  let ι := {U : Set X // (IsOpen U ∧ IsCompact U) ∧ x ∈ U}
  have : Nonempty ι := ⟨⟨Set.univ, ⟨isOpen_univ, isCompact_univ⟩, Set.mem_univ x⟩⟩
  obtain ⟨y, hy⟩ := nonempty_iInter_inter_of_isClosed_constructibleTopology (fun U : ι ↦ U.1)
    (fun U ↦ U.2.1.1) (fun U ↦ U.2.1.2)
    (fun U V ↦ ⟨⟨U.1 ∩ V.1, ⟨U.2.1.1.inter V.2.1.1,
      U.2.1.2.inter_of_isOpen V.2.1.2 U.2.1.1 V.2.1.1⟩, U.2.2, V.2.2⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩)
    hE fun U ↦ mem_closure_iff.mp hx U.1 U.2.1.1 U.2.2
  rw [Set.mem_iInter] at hy
  exact ⟨y, (hy (Classical.arbitrary ι)).2, hb.specializes_iff.mpr fun U hU ↦ (hy ⟨U, hU⟩).1⟩

/-- A constructibly closed subset of a spectral space that is stable under specialization is closed.
-/
@[stacks 0903 "(2)", sga "3 XV 3.3" "partial"]
theorem isClosed_of_isClosed_constructibleTopology_of_stableUnderSpecialization
    (hE : IsClosed[constructibleTopology X] E) (hE_spec : StableUnderSpecialization E) :
    IsClosed E := by
  refine closure_subset_iff_isClosed.mp fun x hx ↦ ?_
  obtain ⟨y, hyE, hyx⟩ := exists_specializes_of_mem_closure_of_isClosed_constructibleTopology hE hx
  exact hE_spec hyx hyE
