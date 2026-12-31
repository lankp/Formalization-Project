/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sober/Generization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sober

/-!
# Generic points of irreducible components and generizations

## Main results

* `TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq`: a point of a sober space is the
  generic point of an irreducible component if and only if it is its only generization.
-/

@[expose] public section

namespace TopologicalSpace

variable {α : Type*} [TopologicalSpace α]

/-- The generic point of an irreducible component of a Kolmogorov space is its only generization. -/
theorem forall_specializes_eq_of_mem_genericPoints [T0Space α] {x : α}
    (hx : x ∈ genericPoints α) (y : α) (hyx : y ⤳ x) : y = x :=
  have hback : closure ({y} : Set α) ⊆ closure ({x} : Set α) :=
    hx.2 isIrreducible_singleton.closure (specializes_iff_closure_subset.mp hyx)
  (hyx.antisymm (specializes_iff_closure_subset.mpr hback)).eq

/-- A point of a sober space that is its only generization is the generic point of an irreducible
component. -/
theorem mem_genericPoints_of_forall_specializes_eq [T0Space α] [QuasiSober α] {x : α}
    (h : ∀ y : α, y ⤳ x → y = x) : x ∈ genericPoints α := by
  set Z : irreducibleComponents α :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  have hZ : (genericPoints.ofComponent Z : α) = x :=
    h _ ((genericPoints.isGenericPoint_ofComponent Z).specializes mem_irreducibleComponent)
  exact hZ ▸ (genericPoints.ofComponent Z).2

/-- A point of a sober space is the generic point of an irreducible component if and only if it is
its only generization. -/
theorem mem_genericPoints_iff_forall_specializes_eq [T0Space α] [QuasiSober α] (x : α) :
    x ∈ genericPoints α ↔ ∀ y : α, y ⤳ x → y = x :=
  ⟨forall_specializes_eq_of_mem_genericPoints, mem_genericPoints_of_forall_specializes_eq⟩

end TopologicalSpace
