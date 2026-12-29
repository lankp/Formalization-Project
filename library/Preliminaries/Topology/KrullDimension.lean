/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace

/-!
# Closed points of a Noetherian space of dimension one

A nonempty open subset of an irreducible Noetherian space of dimension at most one contains all
but finitely many closed points.

## Main results

* `TopologicalSpace.NoetherianSpace.finite_setOf_isClosed_singleton_notMem`: the set of the closed
  points outside a nonempty open subset is finite.
-/

public section

open TopologicalSpace

/-- In an irreducible Noetherian space of dimension at most one, all but finitely many closed
points lie in a given nonempty open subset. -/
theorem TopologicalSpace.NoetherianSpace.finite_setOf_isClosed_singleton_notMem {X : Type*}
    [TopologicalSpace X] [NoetherianSpace X] [IrreducibleSpace X]
    (hX : topologicalKrullDim X ≤ 1) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    {x | IsClosed ({x} : Set X) ∧ x ∉ U}.Finite := by
  obtain ⟨F, hF, hcl, hirr, hUF⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hU.isClosed_compl
  refine (hF.biUnion (t := fun Z ↦ {x | ({x} : Set X) = Z}) fun Z _ ↦
    Set.Subsingleton.finite fun x hx y hy ↦
      Set.singleton_injective (hx.trans hy.symm)).subset fun x ⟨hx, hxU⟩ ↦ ?_
  obtain ⟨Z, hZ, hxZ⟩ : x ∈ ⋃₀ F := hUF ▸ hxU
  refine Set.mem_biUnion hZ ?_
  let P : IrreducibleCloseds X := ⟨{x}, isIrreducible_singleton, hx⟩
  let Q : IrreducibleCloseds X := ⟨Z, hirr Z hZ, hcl Z hZ⟩
  let T : IrreducibleCloseds X :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hPQ : P ≤ Q := Set.singleton_subset_iff.2 hxZ
  have hQT : Q ≤ T := Set.subset_univ Z
  rcases Order.krullDim_le_one_iff.1 hX Q with h | h
  · exact (Set.singleton_subset_iff.2 hxZ).antisymm (h hPQ)
  · obtain ⟨y, hy⟩ := hne
    have hyU : y ∈ Uᶜ := hUF ▸ ⟨Z, hZ, h hQT (Set.mem_univ y)⟩
    exact absurd hy hyU
