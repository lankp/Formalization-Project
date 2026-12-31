/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sober/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sober
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sober spaces

A space is sober if every irreducible closed subset has a unique generic point. Mathlib splits this
property into `T0Space` and `QuasiSober`.

## Main definitions

* `IsSoberSpace`: every irreducible closed subset has a unique generic point.

## Main results

* `isSoberSpace_iff_t0Space_and_quasiSober`: a space is sober if and only if it is Kolmogorov and
  quasi-sober.

## References

* [Stacks Project, Tag 004X](https://stacks.math.columbia.edu/tag/004X)
-/

@[expose] public section

variable {X : Type*} [TopologicalSpace X]

/-- A space is sober if every irreducible closed subset has a unique generic point. -/
@[stacks 004X "sober", sga "4 IV 4.2.1" "sober definition", sga "4 VIII 7.9.3"]
def IsSoberSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ Z : Set X, IsIrreducible Z → IsClosed Z →
    ∃! ξ : X, ξ ∈ Z ∧ Z = closure {ξ}

/-- A space is sober if and only if it is Kolmogorov and quasi-sober. -/
@[ega "0 2.1.3" "special case"]
theorem isSoberSpace_iff_t0Space_and_quasiSober :
    IsSoberSpace X ↔ (T0Space X ∧ QuasiSober X) := by
  refine ⟨fun hS ↦ ⟨?_, ⟨fun {S} hI hC ↦
      (hS S hI hC).exists.imp fun _ ⟨_, h⟩ ↦ h.symm⟩⟩,
    fun ⟨_, _⟩ Z hIrr hClosed ↦ ?_⟩
  · rw [t0Space_iff_inseparable]
    intro x y hxy
    have hclo : closure {x} = closure {y} := inseparable_iff_closure_eq.mp hxy
    obtain ⟨_, _, huniq⟩ := hS (closure {x}) isIrreducible_singleton.closure isClosed_closure
    rw [huniq x ⟨subset_closure rfl, rfl⟩, huniq y ⟨hclo ▸ subset_closure rfl, hclo⟩]
  · obtain ⟨ξ, hξ⟩ := QuasiSober.sober hIrr hClosed
    refine ⟨ξ, ⟨hξ ▸ subset_closure rfl, hξ.symm⟩, ?_⟩
    rintro y ⟨_, hyZ⟩
    exact (inseparable_iff_closure_eq.mpr (by rw [← hyZ, hξ])).eq
