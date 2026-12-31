/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Spectral/CompactOpenNeighborhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Spectral.QuasiCompactOpenInter

/-!
# Quasi-compact open neighbourhoods

The quasi-compact open neighbourhoods of a quasi-compact subset `E` of a spectral space form a
directed set of spectral spaces. Their intersection is the set of generalizations of points of `E`.

## Main definitions

* `SpectralSubset.CompactOpenNeighborhood`: the set of quasi-compact open neighbourhoods of a
  subset, ordered by inclusion.

## Main results

* `SpectralSubset.CompactOpenNeighborhood.instSpectralSpace`: the neighbourhoods are spectral
  spaces.
* `SpectralSubset.generalizationsOf_eq_iInter_compactOpenNeighborhood`: their intersection.

## References

* [Stacks Project, Tag 0A31](https://stacks.math.columbia.edu/tag/0A31)
-/

@[expose] public section

open TopologicalSpace

universe u

namespace SpectralSubset

variable {X : Type u} [TopologicalSpace X]

/-- The quasi-compact open neighbourhoods of a subset `E`, ordered by inclusion. It is an
abbreviation, so that the order of `Set X` applies. -/
abbrev CompactOpenNeighborhood (E : Set X) :=
  { U : Set X // IsOpen U ∧ IsCompact U ∧ E ⊆ U }

namespace CompactOpenNeighborhood

variable (E : Set X)

/-- The whole space is a quasi-compact open neighbourhood of any subset. -/
instance [CompactSpace X] : Nonempty (CompactOpenNeighborhood E) :=
  ⟨⟨Set.univ, isOpen_univ, isCompact_univ, Set.subset_univ E⟩⟩

/-- Two quasi-compact open neighbourhoods of `E` in a quasi-separated space contain a third. -/
instance [QuasiSeparatedSpace X] : IsCodirectedOrder (CompactOpenNeighborhood E) :=
  ⟨fun U V ↦
    ⟨⟨(U : Set X) ∩ (V : Set X), U.2.1.inter V.2.1,
        QuasiSeparatedSpace.inter_isCompact _ _ U.2.1 U.2.2.1 V.2.1 V.2.2.1,
        fun _ hx ↦ ⟨U.2.2.2 hx, V.2.2.2 hx⟩⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩⟩

/-- A quasi-compact open subset of a spectral space is a spectral space. -/
instance instSpectralSpace [SpectralSpace X] (U : CompactOpenNeighborhood E) :
    SpectralSpace (U : Set X) :=
  have : CompactSpace (U : Set X) := isCompact_iff_compactSpace.mp U.2.2.1
  Topology.IsOpenEmbedding.spectralSpace U.2.1.isOpenEmbedding_subtypeVal

end CompactOpenNeighborhood

/-- The generalizations of the points of a quasi-compact subset `E` form the intersection of the
quasi-compact open neighbourhoods of `E`. -/
theorem generalizationsOf_eq_iInter_compactOpenNeighborhood [SpectralSpace X]
    (E : Set X) (hE : IsCompact E) :
    generalizationsOf E =
      ⋂ U : CompactOpenNeighborhood E, (U : Set X) := by
  obtain ⟨S, hWS, hS⟩ :=
    isInterCompactOpen_of_isGeneralizationsOfCompact (generalizationsOf E) ⟨E, hE, rfl⟩
  ext x
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ Set.mem_iInter.mpr fun U ↦ hxy.mem_open U.2.1 (U.2.2.2 hy),
    fun hx ↦ ?_⟩
  rw [hWS]
  exact Set.mem_sInter.mpr fun s hs ↦ Set.mem_iInter.mp hx ⟨s, (hS s hs).1, (hS s hs).2,
    fun y hy ↦ Set.mem_sInter.mp (hWS ▸ ⟨y, hy, specializes_refl y⟩) s hs⟩

end SpectralSubset
