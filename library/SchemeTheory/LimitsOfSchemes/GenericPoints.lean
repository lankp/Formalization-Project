/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChowQcqs/Basic.lean (in part)
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober

/-!
# Generic points of a Noetherian space
-/

@[expose] public section

open TopologicalSpace

namespace AlgebraicGeometry

/-- A dense open of a Noetherian space contains every generic point. -/
theorem genericPoints_mem_of_dense {T : Type*} [TopologicalSpace T] [NoetherianSpace T]
    (V : Opens T) (hV : Dense (V : Set T)) (η : genericPoints T) : η.1 ∈ V := by
  obtain ⟨W, hW, hne, hsub⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ η.2
  obtain ⟨x, hxV, hxW⟩ := hV.exists_mem_open hW hne
  exact ((genericPoints.isGenericPoint η).mem_open_set_iff V.isOpen).2 ⟨x, hsub hxW, hxV⟩

end AlgebraicGeometry
