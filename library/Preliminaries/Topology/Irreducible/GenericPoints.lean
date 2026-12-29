/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Irreducible/GenericPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Sober
public import Preliminaries.Topology.Sober.Generization

/-!
# Generic points of irreducible components under a homeomorphism

A homeomorphism matches up the irreducible components of two spaces, hence their generic
points.

## Main results

* `Homeomorph.mem_genericPoints`: a homeomorphism carries a generic point of an irreducible
  component to a generic point of an irreducible component.
* `Homeomorph.mem_genericPoints_iff`: the two conditions are equivalent, so the generic points
  of one space are exactly the preimages of those of the other.
-/

@[expose] public section

open TopologicalSpace

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism carries the generic point of an irreducible component to the generic point
of an irreducible component. -/
theorem mem_genericPoints (e : X ≃ₜ Y) {x : X} (hx : x ∈ genericPoints X) :
    e x ∈ genericPoints Y := by
  change closure ({e x} : Set Y) ∈ irreducibleComponents Y
  rw [← Set.image_singleton, ← e.image_closure]
  exact image_mem_irreducibleComponents_of_isPreirreducible_fiber e e.continuous e.isOpenMap
    (fun _ ↦ (Set.subsingleton_singleton.preimage e.injective).isPreirreducible) e.surjective hx

/-- A homeomorphism identifies the generic points of the irreducible components of its source
with those of its target. -/
theorem mem_genericPoints_iff (e : X ≃ₜ Y) (x : X) :
    e x ∈ genericPoints Y ↔ x ∈ genericPoints X :=
  ⟨fun hx ↦ by simpa using e.symm.mem_genericPoints hx, e.mem_genericPoints⟩

end Homeomorph

end
