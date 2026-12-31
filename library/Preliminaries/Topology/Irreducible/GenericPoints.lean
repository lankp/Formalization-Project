/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Irreducible/GenericPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sober

/-!
# Generic points of irreducible components and homeomorphisms

## Main results

* `Homeomorph.mem_genericPoints_iff`: a point is the generic point of an irreducible component if
  and only if its image under a homeomorphism is.
-/

@[expose] public section

open TopologicalSpace

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image under a homeomorphism of a generic point of an irreducible component is one. -/
theorem mem_genericPoints (e : X ≃ₜ Y) {x : X} (hx : x ∈ genericPoints X) :
    e x ∈ genericPoints Y := by
  change closure ({e x} : Set Y) ∈ irreducibleComponents Y
  rw [← Set.image_singleton, ← e.image_closure]
  exact image_mem_irreducibleComponents_of_isPreirreducible_fiber e e.continuous e.isOpenMap
    (fun _ ↦ (Set.subsingleton_singleton.preimage e.injective).isPreirreducible) e.surjective hx

/-- A point is a generic point of an irreducible component if and only if its image under a
homeomorphism is one. -/
theorem mem_genericPoints_iff (e : X ≃ₜ Y) (x : X) :
    e x ∈ genericPoints Y ↔ x ∈ genericPoints X :=
  ⟨fun hx ↦ by simpa using e.symm.mem_genericPoints hx, e.mem_genericPoints⟩

end Homeomorph
