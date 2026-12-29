/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Spectral/PrespectralOpenSurjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import Mathlib.Topology.Spectral.Prespectral

/-!
# Prespectrality and spectrality along a continuous open surjection

Prespectrality — the condition that the quasi-compact open subsets form a topological basis —
descends along a continuous open surjection. If `f : X → Y` is continuous, open and surjective
and `X` is prespectral, then the images of the quasi-compact opens of `X` are quasi-compact
opens of `Y` which form a basis of `Y`.

## Main results

* `prespectralSpace_of_isOpenMap_surjective`: the target of a continuous open surjection from
  a prespectral space is prespectral.

## Implementation notes

Only the images of the quasi-compact opens of the source are used as a basis; they are open
because `f` is open and quasi-compact because `f` is continuous, and they are a basis because
a point of the target lifts and its lift has a quasi-compact open neighbourhood inside the
preimage of any given open set.

The companion statements for the remaining conditions in the definition of a spectral space do
*not* descend along an arbitrary continuous open surjection. They do descend once the
saturation `f ⁻¹' (f '' V)` of every quasi-compact open `V` of the source is quasi-compact,
that is once `f` is quasi-compact; together with the Kolmogorov property of the target, which
has to be supplied, this gives `spectralSpace_of_isOpenMap_surjective`. Quasi-separatedness is
then the image of an intersection of two quasi-compact opens of the source, and quasi-sobriety
is the compactness of the source in its constructible topology (Stacks 0901): the preimages of
an irreducible closed set and of the quasi-compact opens meeting it are closed in that topology
and have the finite intersection property, and the image of a point of their intersection is a
generic point.
-/

@[expose] public section

open TopologicalSpace Topology

/-- The target of a continuous open surjection from a prespectral space is prespectral: the
images of the quasi-compact opens of the source are quasi-compact opens forming a basis. -/
theorem prespectralSpace_of_isOpenMap_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [PrespectralSpace X] {f : X → Y}
    (hf : Continuous f) (hopen : IsOpenMap f) (hsurj : Function.Surjective f) :
    PrespectralSpace Y := by
  refine PrespectralSpace.of_isTopologicalBasis
    (B := (fun V : Set X ↦ f '' V) '' {V : Set X | IsOpen V ∧ IsCompact V}) ?_ ?_
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨V, ⟨hVopen, -⟩, rfl⟩
      exact hopen V hVopen
    · intro y W hy hW
      obtain ⟨x, rfl⟩ := hsurj y
      obtain ⟨V, ⟨hVopen, hVcompact⟩, hxV, hVW⟩ :=
        PrespectralSpace.isTopologicalBasis (X := X) |>.exists_subset_of_mem_open hy
          (hW.preimage hf)
      exact ⟨f '' V, ⟨V, ⟨hVopen, hVcompact⟩, rfl⟩, ⟨x, hxV, rfl⟩,
        Set.image_subset_iff.mpr hVW⟩
  · rintro _ ⟨V, ⟨-, hVcompact⟩, rfl⟩
    exact hVcompact.image hf

end
