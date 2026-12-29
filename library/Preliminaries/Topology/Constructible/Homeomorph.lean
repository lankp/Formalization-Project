/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Constructible/Homeomorph.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.Constructible

/-!
# Constructibility is a homeomorphism invariant

A homeomorphism is an open embedding with retrocompact — indeed full — range, so it reflects
and preserves both constructibility and local constructibility.

## Main results

* `Homeomorph.isLocallyConstructible_preimage_iff`
-/

@[expose] public section

open Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset of the target of a homeomorphism is locally constructible exactly when its
preimage is. -/
theorem Homeomorph.isLocallyConstructible_preimage_iff (e : X ≃ₜ Y) (s : Set Y) :
    IsLocallyConstructible (e ⁻¹' s) ↔ IsLocallyConstructible s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage_of_isOpenEmbedding e.isOpenEmbedding⟩
  simpa [Set.preimage_preimage] using h.preimage_of_isOpenEmbedding e.symm.isOpenEmbedding

end
