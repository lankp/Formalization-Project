/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Spectral/PrespectralOpenSurjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Spectral.Prespectral

/-!
# Prespectral spaces and open surjections

## Main results

* `prespectralSpace_of_isOpenMap_surjective`: the target of a continuous open surjection from a
  prespectral space is prespectral.
-/

@[expose] public section

open TopologicalSpace Topology

/-- The target of a continuous open surjection from a prespectral space is prespectral. -/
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
