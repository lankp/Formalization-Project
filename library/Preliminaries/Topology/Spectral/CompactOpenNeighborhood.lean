/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Spectral/CompactOpenNeighborhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Spectral.InverseLimits
public import Preliminaries.Topology.Spectral.QuasiCompactOpenInter

/-!
# Quasi-compact open neighbourhoods of a quasi-compact subset

Let `E` be a quasi-compact subset of a spectral space `X`. The quasi-compact open
neighbourhoods of `E` form a codirected poset, every member of it is a spectral space, and the
set of points which specialize to a point of `E` is its inverse limit.

## Main definitions

* `SpectralSubset.CompactOpenNeighborhood` is the poset of quasi-compact open neighbourhoods of
  a subset, ordered by inclusion.

## Main results

* `SpectralSubset.CompactOpenNeighborhood.instSpectralSpace`: a quasi-compact open
  neighbourhood in a spectral space is itself spectral.
* `SpectralSubset.generalizationsOf_eq_iInter_compactOpenNeighborhood`: the points specializing
  to `E` are exactly the intersection of the quasi-compact open neighbourhoods of `E`.

## Implementation notes

The index poset is a subtype of `Set X`, so it inherits its order and hence its
`SmallCategory` structure from `Set X`; a morphism `U ⟶ V` is an inclusion `U ⊆ V`, which makes
the diagram of inclusions covariant and the poset codirected rather than directed. The inverse
limit is the explicit compatible-family model `SpectralSubset.InvLimit`, and the stated
homeomorphism is canonical: each of its coordinates is the inclusion of the generalization set
into the corresponding neighbourhood. Spectrality of a member does not need the compactness
of `E`.

## References

* [Stacks Project, Lemma 0A31](https://stacks.math.columbia.edu/tag/0A31)
* [Stacks Project, Lemma 0902](https://stacks.math.columbia.edu/tag/0902)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace SpectralSubset

variable {X : Type u} [TopologicalSpace X]

/-- The quasi-compact open neighbourhoods of a subset `E`, ordered by inclusion. -/
abbrev CompactOpenNeighborhood (E : Set X) :=
  { U : Set X // IsOpen U ∧ IsCompact U ∧ E ⊆ U }

namespace CompactOpenNeighborhood

variable (E : Set X)

/-- The whole space is a quasi-compact open neighbourhood of any subset. -/
instance [CompactSpace X] : Nonempty (CompactOpenNeighborhood E) :=
  ⟨⟨Set.univ, isOpen_univ, isCompact_univ, Set.subset_univ E⟩⟩

/-- The quasi-compact open neighbourhoods of `E` are codirected: the intersection of two of
them is again one, using that a spectral space is quasi-separated. -/
instance [QuasiSeparatedSpace X] : IsCodirectedOrder (CompactOpenNeighborhood E) :=
  ⟨fun U V ↦
    ⟨⟨(U : Set X) ∩ (V : Set X), U.2.1.inter V.2.1,
        QuasiSeparatedSpace.inter_isCompact _ _ U.2.1 U.2.2.1 V.2.1 V.2.2.1,
        fun _ hx ↦ ⟨U.2.2.2 hx, V.2.2.2 hx⟩⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩⟩

/-- **Stacks 0902 for a quasi-compact open.** A quasi-compact open neighbourhood in a spectral
space is itself a spectral space. This does not use compactness of `E`. -/
instance instSpectralSpace [SpectralSpace X] (U : CompactOpenNeighborhood E) :
    SpectralSpace (U : Set X) :=
  letI : CompactSpace (U : Set X) := isCompact_iff_compactSpace.mp U.2.2.1
  Topology.IsOpenEmbedding.spectralSpace U.2.1.isOpenEmbedding_subtypeVal

end CompactOpenNeighborhood

/-- The points which specialize to a point of a quasi-compact set `E` are exactly the
intersection of the quasi-compact open neighbourhoods of `E`. -/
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

end
