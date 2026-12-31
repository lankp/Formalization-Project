/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/LocalDimensionComponents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.NoetherianSpace
public import Preliminaries.Topology.Dimension.ClosedSubsetDimension
public import Preliminaries.Topology.Dimension.Krull
public import Preliminaries.Topology.Dimension.MaximalPointDrop
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Irreducible components of an open subspace

The closure of an irreducible component of an open subspace is an irreducible component of the
space.

## Main results

* `closure_image_mem_irreducibleComponents_of_isOpen`: the closure of an irreducible component of an
  open subspace is an irreducible component of the ambient space.
-/

@[expose] public section

open Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-! ### Components of an open subspace -/

section OpenSubspace

variable {N : Set X} (hN : IsOpen N)

include hN

/-- **The closure of an irreducible component of an open subspace is an irreducible component.**
A larger irreducible subset of `X` meets `N` in an irreducible subset of the subspace `N`
containing the given component, hence equal to it; and an irreducible set lies in the closure of
its intersection with any open set it meets. -/
@[ega "0 2.1.6" "partial"]
theorem closure_image_mem_irreducibleComponents_of_isOpen
    {D : Set N} (hD : D ∈ irreducibleComponents N) :
    closure (Subtype.val '' D) ∈ irreducibleComponents X := by
  have himg : IsIrreducible (Subtype.val '' D : Set X) :=
    hD.1.image _ continuous_subtype_val.continuousOn
  refine ⟨isIrreducible_iff_closure.mpr himg, fun Z hZ hsub => ?_⟩
  have hZN : (Z ∩ N).Nonempty := by
    obtain ⟨w, hw⟩ := hD.1.nonempty
    exact ⟨(w : X), hsub (subset_closure ⟨w, hw, rfl⟩), w.2⟩
  have hirrZN : IsIrreducible (Subtype.val ⁻¹' Z : Set N) := by
    have h₁ : IsIrreducible (Z ∩ N) := ⟨hZN, hZ.isPreirreducible.inter_of_isOpen hN⟩
    rw [← Subtype.preimage_coe_inter_self N Z]
    exact isIrreducible_preimage_subtypeVal h₁ fun _ h => h.2
  have hDsub : D ⊆ (Subtype.val ⁻¹' Z : Set N) := fun w hw =>
    hsub (subset_closure ⟨w, hw, rfl⟩)
  have hDeq : D = (Subtype.val ⁻¹' Z : Set N) := Set.Subset.antisymm hDsub (hD.2 hirrZN hDsub)
  refine (subset_closure_inter_of_isPreirreducible_of_isOpen hZ.isPreirreducible hN hZN).trans ?_
  refine closure_mono fun z hz => ⟨⟨z, hz.2⟩, ?_, rfl⟩
  rw [hDeq]
  exact hz.1

end OpenSubspace

end
