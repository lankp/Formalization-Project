/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Spectral/ConstructibleProfinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Spectral.ConstructibleTopology
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The constructible topology is totally disconnected

## Main results

* `totallySeparatedSpace_withConstructibleTopology`: the constructible topology of a prespectral
  Kolmogorov space is totally separated.

## References

* [Stacks Project, Tag 0901](https://stacks.math.columbia.edu/tag/0901)
-/

@[expose] public section

open Topology TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

open WithConstructibleTopology in
/-- The constructible topology of a prespectral Kolmogorov space is totally separated. -/
@[ega "IV 1.9.15" "(ii), (iii)"]
instance totallySeparatedSpace_withConstructibleTopology
    [T0Space X] [PrespectralSpace X] :
    TotallySeparatedSpace (WithConstructibleTopology X) := by
  refine ⟨fun x _ y _ hxy ↦ ?_⟩
  obtain ⟨U, hU, hUxor⟩ := exists_isOpen_xor_mem (X := X)
    (show ofConstructible x ≠ ofConstructible y from fun h ↦ hxy (ofConstructible.injective h))
  rcases hUxor with ⟨hxU, hyU⟩ | ⟨hyU, hxU⟩
  · obtain ⟨V, hV, hxV, hyV⟩ := exists_isClopen_constructibleTopology_of_mem_isOpen hU hxU hyU
    exact ⟨ofConstructible ⁻¹' V, ofConstructible ⁻¹' Vᶜ,
      isOpen_preimage_ofConstructible.mpr hV.2,
      isOpen_preimage_ofConstructible.mpr (@IsClopen.compl X (constructibleTopology X) V hV).2,
      hxV, hyV, fun z _ ↦ (Classical.em (ofConstructible z ∈ V)).imp id id,
      disjoint_compl_right.preimage _⟩
  · obtain ⟨V, hV, hyV, hxV⟩ := exists_isClopen_constructibleTopology_of_mem_isOpen hU hyU hxU
    exact ⟨ofConstructible ⁻¹' Vᶜ, ofConstructible ⁻¹' V,
      isOpen_preimage_ofConstructible.mpr (@IsClopen.compl X (constructibleTopology X) V hV).2,
      isOpen_preimage_ofConstructible.mpr hV.2,
      hxV, hyV, fun z _ ↦ (Classical.em (ofConstructible z ∈ V)).symm.imp id id,
      disjoint_compl_left.preimage _⟩

/-- The constructible topology of a prespectral Kolmogorov space is totally disconnected. -/
instance totallyDisconnectedSpace_withConstructibleTopology
    [T0Space X] [PrespectralSpace X] :
    TotallyDisconnectedSpace (WithConstructibleTopology X) :=
  TotallySeparatedSpace.totallyDisconnectedSpace _

add_to_ega "IV 1.9.15" "(iii) suff., spectral" compactSpace_withConstructibleTopology
