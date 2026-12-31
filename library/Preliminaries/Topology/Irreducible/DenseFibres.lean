/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Irreducible/DenseFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Irreducible

/-!
# Irreducibility from a dense set of irreducible fibres

## Main results

* `IsIrreducible.preimage_of_dense_isIrreducible_fiber`: the preimage of an irreducible set `V`
  under an open map is irreducible if the points of `V` with irreducible fibre are dense in `V`.
* `irreducibleSpace_of_isOpenMap_of_dense_isIrreducible_fiber`: the case where `V` is the whole
  space.

## Implementation notes

Mathlib's `IsPreirreducible.preimage_of_dense_isPreirreducible_fiber` is the same statement for
preirreducible sets, which can be empty.
-/

@[expose] public section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Let `f : X → Y` be an open map and `V` an irreducible subset of `Y` such that the points of `V`
with irreducible fibre are dense in `V`. Then the preimage of `V` is irreducible. -/
theorem IsIrreducible.preimage_of_dense_isIrreducible_fiber
    {V : Set Y} (hV : IsIrreducible V) (f : X → Y) (hfopen : IsOpenMap f)
    (hfib : V ⊆ closure (V ∩ {y | IsIrreducible (f ⁻¹' {y})})) :
    IsIrreducible (f ⁻¹' V) := by
  refine ⟨?_, hV.2.preimage_of_dense_isPreirreducible_fiber f hfopen
    (hfib.trans (closure_mono (Set.inter_subset_inter_right V fun _y hy ↦ hy.2)))⟩
  obtain ⟨y, hyV⟩ := hV.nonempty
  obtain ⟨y', hy'V, hy'irr⟩ := closure_nonempty_iff.mp ⟨y, hfib hyV⟩
  obtain ⟨x, hx⟩ := hy'irr.nonempty
  have hfx : f x = y' := hx
  exact ⟨x, by rw [Set.mem_preimage, hfx]; exact hy'V⟩

/-- Let `f : X → Y` be an open map to an irreducible space such that the points with irreducible
fibre are dense. Then `X` is irreducible. -/
theorem irreducibleSpace_of_isOpenMap_of_dense_isIrreducible_fiber
    [IrreducibleSpace Y] {f : X → Y} (hfopen : IsOpenMap f)
    (hfib : Dense {y : Y | IsIrreducible (f ⁻¹' {y})}) :
    IrreducibleSpace X := by
  have h : IsIrreducible (Set.univ : Set X) := by
    have h' := (IrreducibleSpace.isIrreducible_univ Y).preimage_of_dense_isIrreducible_fiber
      f hfopen (by rw [Set.univ_inter]; exact fun y _ ↦ hfib y)
    rwa [Set.preimage_univ] at h'
  rw [irreducibleSpace_def, Set.top_eq_univ]
  exact h
