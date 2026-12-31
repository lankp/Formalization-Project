/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Spectral/ConstructiblyClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; the proofs.
-/
module

public import Preliminaries.Topology.Spectral.ConstructiblyClosedStable
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Constructibly closed subspaces of a spectral space

A subset `E` of a spectral space `X` that is closed in the constructible topology is a spectral
space in the topology induced from `X`.

## Main results

* `isSpectralMap_subtypeVal_of_isClosed_constructibleTopology`: the inclusion of `E` is a spectral
  map.
* `quasiSober_of_isClosed_constructibleTopology`: `E` is quasi-sober.
* `spectralSpace_of_isClosed_constructibleTopology`: `E` is a spectral space.

## References

* [Stacks Project, Tag 0902](https://stacks.math.columbia.edu/tag/0902)
-/

@[expose] public section

open TopologicalSpace Topology Set

variable {X : Type*} [TopologicalSpace X] [SpectralSpace X] (E : Set X)

/-- The inclusion of a constructibly closed subset of a spectral space is a spectral map. -/
lemma isSpectralMap_subtypeVal_of_isClosed_constructibleTopology
    (hE : IsClosed[constructibleTopology X] E) : IsSpectralMap (Subtype.val : E → X) where
  toContinuous := continuous_subtype_val
  isCompact_preimage_of_isOpen U hUo hUc := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe]
    exact (@IsClosed.inter X E U (constructibleTopology X) hE
      (hUc.isClosed_constructibleTopology_of_isOpen hUo)).isCompact_of_constructibleTopology

/-- A constructibly closed subset of a spectral space is quasi-separated. -/
lemma quasiSeparatedSpace_of_isClosed_constructibleTopology
    (hE : IsClosed[constructibleTopology X] E) : QuasiSeparatedSpace E := by
  have hb := (IsInducing.subtypeVal (Y := X) (t := E)).isTopologicalBasis
    (PrespectralSpace.isTopologicalBasis (X := X))
  rw [image_eq_range] at hb
  refine .of_isTopologicalBasis hb fun U V ↦ ?_
  rw [← preimage_inter]
  have h := isSpectralMap_subtypeVal_of_isClosed_constructibleTopology E hE
  exact h.isCompact_preimage_of_isOpen
    (U.2.1.inter V.2.1) (U.2.2.inter_of_isOpen V.2.2 U.2.1 V.2.1)

/-- A constructibly closed subset of a spectral space is quasi-sober. -/
@[sga "4 IV 9.1.11" "partial"]
lemma quasiSober_of_isClosed_constructibleTopology (hE : IsClosed[constructibleTopology X] E) :
    QuasiSober E := by
  refine ⟨fun {S} hSi hSc ↦ ?_⟩
  obtain ⟨T, hT, rfl⟩ := isClosed_induced_iff.mp hSc
  have hS : IsClosed[constructibleTopology X] (E ∩ T) :=
    @IsClosed.inter X E T (constructibleTopology X) hE hT.isClosed_constructibleTopology
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober
    (hSi.image _ continuous_subtype_val.continuousOn).closure isClosed_closure
  rw [Subtype.image_preimage_coe] at hξ
  obtain ⟨y, hy, hyξ⟩ :=
    exists_specializes_of_mem_closure_of_isClosed_constructibleTopology hS hξ.mem
  refine ⟨⟨y, hy.1⟩, isGenericPoint_iff_specializes.mpr fun z ↦ ?_⟩
  rw [← IsInducing.subtypeVal.specializes_iff]
  exact ⟨fun h ↦ h.mem_closed hT hy.2, fun hz ↦
    hyξ.trans (hξ.specializes (subset_closure ⟨z.2, hz⟩))⟩

/-- A subset of a spectral space that is closed in the constructible topology is a spectral space in
the induced topology. -/
@[stacks 0902, sga "4 IV 9.1.11" "partial"]
theorem spectralSpace_of_isClosed_constructibleTopology
    (hE : IsClosed[constructibleTopology X] E) : SpectralSpace E :=
  have := isCompact_iff_compactSpace.mp hE.isCompact_of_constructibleTopology
  have := quasiSober_of_isClosed_constructibleTopology E hE
  have := quasiSeparatedSpace_of_isClosed_constructibleTopology E hE
  have := PrespectralSpace.of_isInducing _ IsInducing.subtypeVal
    (isSpectralMap_subtypeVal_of_isClosed_constructibleTopology E hE)
  .mk
