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
# The local dimension at a point is attained on an irreducible component through it

Let `X` be a topological space and `x ∈ X` a point with a Noetherian open neighbourhood — which
is what local Noetherianity of `X` provides at every point. Then some irreducible component `T`
of `X` containing `x` satisfies

`dim_x(T) = dim_x(X)`,

so that the dimension of `X` at `x` is the maximum of the dimensions at `x` of the irreducible
components of `X` through `x`.

The inequality `dim_x(T) ≤ dim_x(X)` is `topologicalKrullDimAt_le_of_isEmbedding` and needs no
hypothesis at all. For the other one, a Noetherian space has finitely many irreducible
components; deleting those that miss `x`, and intersecting with one neighbourhood of `x` per
remaining component on which that component's local dimension is already attained, leaves an
open neighbourhood `W` of `x` covered by finitely many closed sets, one inside each of those
neighbourhoods. The dimension of a space carrying such a cover is bounded by the dimensions of
the members of the cover, so `dim(W) ≤ max_T dim_x(T)`, while `dim_x(X) ≤ dim(W)` because `W` is
one of the neighbourhoods the infimum defining `dim_x(X)` runs over.

## Main results

* `closure_image_mem_irreducibleComponents_of_isOpen`: the closure of an irreducible component of
  an open subspace is an irreducible component of the ambient space.

## Implementation notes

The Noetherian neighbourhood is carried as `(hN : IsOpen N) (hxN : x ∈ N) [NoetherianSpace ↥N]`,
the shape `Preliminaries.Topology.Dimension.MaximalPointDrop` already uses and exactly what
`TopologicalSpace.IsLocallyNoetherianSpace` unfolds to at a point; no predicate for local
Noetherianity is needed, and this module stays independent of the files that define one.

The argument itself is run on a Noetherian space, in
`exists_mem_irreducibleComponents_topologicalKrullDimAt_eq_of_noetherianSpace`, and then
transported to the neighbourhood: this keeps the components free of a second layer of subtypes.
Transporting is what the two lemmas on components of an open subspace are for.

The components through the point are indexed by the subtype of the set of them rather than by a
`Finset`, so that the neighbourhood chosen for each comes from a single `choose`; the subtype is
finite because a Noetherian space has finitely many irreducible components.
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
