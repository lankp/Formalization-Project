/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.NoetherianSpace

/-!
# Points which are irreducible components of a connected space

If a closed point of a connected Noetherian space lies on no larger irreducible closed subset, then
the space is this point.

## Main results

* `TopologicalSpace.NoetherianSpace.eq_of_forall_isIrreducible_eq_singleton`
* `TopologicalSpace.NoetherianSpace.eq_singleton_of_forall_isIrreducible_eq_singleton`
-/

@[expose] public section

namespace TopologicalSpace.NoetherianSpace

variable {X : Type*} [TopologicalSpace X]

/-- Let $x$ be a point of a connected Noetherian space.  If $\{x\}$ is the only irreducible closed
subset which contains $x$, then every point is equal to $x$. -/
theorem eq_of_forall_isIrreducible_eq_singleton [NoetherianSpace X] [PreconnectedSpace X] {x : X}
    (h : ∀ S : Set X, IsIrreducible S → IsClosed S → x ∈ S → S = {x}) (y : X) : y = x := by
  have hx : IsClosed ({x} : Set X) :=
    h _ isIrreducible_irreducibleComponent isClosed_irreducibleComponent
      mem_irreducibleComponent ▸ isClosed_irreducibleComponent
  have ho : ({x} : Set X)ᶜ = ⋃₀ (irreducibleComponents X \ {{x}}) := by
    ext z
    refine ⟨fun hz ↦ ⟨irreducibleComponent z, ⟨irreducibleComponent_mem_irreducibleComponents z,
      fun e ↦ hz (e ▸ mem_irreducibleComponent)⟩, mem_irreducibleComponent⟩, ?_⟩
    rintro ⟨S, ⟨hS, hne⟩, hz⟩ rfl
    exact hne (h S hS.1 (isClosed_of_mem_irreducibleComponents S hS) hz)
  have ho' : IsOpen ({x} : Set X) := by
    rw [← isClosed_compl_iff, ho]
    exact ((finite_irreducibleComponents (α := X)).sdiff).isClosed_sUnion fun S hS ↦
      isClosed_of_mem_irreducibleComponents S hS.1
  exact (IsClopen.eq_univ ⟨hx, ho'⟩ ⟨x, rfl⟩ ▸ Set.mem_univ y : y ∈ ({x} : Set X))

/-- Let $T$ be a connected closed subset of a Noetherian space and $x \in T$.  If $\{x\}$ is the
only irreducible closed subset of $T$ which contains $x$, then $T = \{x\}$. -/
theorem eq_singleton_of_forall_isIrreducible_eq_singleton [NoetherianSpace X] {T : Set X}
    (hT : IsPreconnected T) (hc : IsClosed T) {x : X} (hx : x ∈ T)
    (h : ∀ S ⊆ T, IsIrreducible S → IsClosed S → x ∈ S → S = {x}) : T = {x} := by
  have := isPreconnected_iff_preconnectedSpace.1 hT
  have : NoetherianSpace T := Topology.IsInducing.subtypeVal.noetherianSpace
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy ↦ congrArg Subtype.val
    (eq_of_forall_isIrreducible_eq_singleton (X := T) (x := ⟨x, hx⟩) (fun S hS hSc hxS ↦ ?_)
      ⟨y, hy⟩)⟩
  refine Subtype.val_injective.image_injective ?_
  rw [Set.image_singleton]
  exact h _ (Subtype.coe_image_subset T S)
    (hS.image _ continuous_subtype_val.continuousOn) (hc.isClosedMap_subtype_val _ hSc)
    ⟨_, hxS, rfl⟩

end TopologicalSpace.NoetherianSpace
