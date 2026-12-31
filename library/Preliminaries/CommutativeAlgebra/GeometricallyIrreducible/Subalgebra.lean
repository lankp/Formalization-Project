/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIrreducible/Subalgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Irreducible
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Images of irreducible spaces

`irreducibleSpace_of_denseRange`: the target of a continuous map with dense image from an
irreducible space is irreducible.
-/

@[expose] public section

universe u v w w₁ w₂

/-! ## Auxiliary topological lemmas -/

/-- A continuous map with dense range from an irreducible space makes the target
irreducible. -/
@[ega "0 2.1.5" "more general"]
theorem irreducibleSpace_of_denseRange {X : Type*} [TopologicalSpace X]
    {Y : Type*} [TopologicalSpace Y] [IrreducibleSpace X] {g : X → Y}
    (hg : Continuous g) (hd : DenseRange g) : IrreducibleSpace Y := by
  rw [irreducibleSpace_def]
  have h : IsIrreducible (closure (g '' Set.univ)) :=
    (((irreducibleSpace_def X).mp ‹_›).image g hg.continuousOn).closure
  rwa [Set.image_univ, hd.closure_range] at h
