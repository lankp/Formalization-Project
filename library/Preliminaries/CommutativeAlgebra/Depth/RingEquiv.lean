/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Depth/RingEquiv.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs

/-!
# Depth is invariant under ring isomorphisms

## Main results

* `Module.depth_eq_of_ringEquiv`: `Module.depth A I A = Module.depth B (I.map e) B` for a ring
  isomorphism `e : A ≃+* B`.
* `Module.depth_self_eq_of_ringEquiv`: isomorphic local rings have the same depth.
-/

@[expose] public section

/-- A ring isomorphism matches the regular sequences in an ideal with those in its image, so the
depth of a ring along an ideal is at most the depth of the target along the image ideal. -/
theorem Module.depth_le_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (I : Ideal A) : Module.depth A I A ≤ Module.depth B (I.map (e : A →+* B)) B := by
  have hI : I • (⊤ : Submodule A A) = ⊤ ↔ (I.map (e : A →+* B)) • (⊤ : Submodule B B) = ⊤ := by
    simp [Ideal.map_eq_top_of_bijective (e : A →+* B) e.bijective]
  rw [Module.depth, Module.depth]
  by_cases h : I • (⊤ : Submodule A A) = ⊤
  · rw [ite_eq_left h, ite_eq_left (hI.1 h)]
  · rw [ite_eq_right h, ite_eq_right fun hc ↦ h (hI.2 hc)]
    refine iSup₂_le fun rs ⟨hmem, hreg⟩ ↦ ?_
    have hreg' : RingTheory.Sequence.IsRegular B (rs.map (e : A →+* B)) := by
      refine (AddEquiv.isRegular_congr (e := e.toAddEquiv) ?_).1 hreg
      exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x ↦ by
        simp [e.map_mul r x])
    have hmem' : ∀ r ∈ rs.map (e : A →+* B), r ∈ I.map (e : A →+* B) := by
      intro r hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
      exact Ideal.mem_map_of_mem _ (hmem a ha)
    calc ((rs.length : ℕ∞)) = (((rs.map (e : A →+* B)).length : ℕ∞)) := by simp
      _ ≤ _ := le_iSup₂ (f := fun (rs : List B) (_ : rs ∈ {rs : List B |
            (∀ r ∈ rs, r ∈ I.map (e : A →+* B)) ∧ RingTheory.Sequence.IsRegular B rs}) ↦
            ((rs.length : ℕ∞))) _ ⟨hmem', hreg'⟩

/-- The depth of a ring along an ideal is invariant under a ring isomorphism. -/
theorem Module.depth_eq_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (I : Ideal A) : Module.depth A I A = Module.depth B (I.map (e : A →+* B)) B := by
  refine le_antisymm (Module.depth_le_of_ringEquiv e I) ?_
  have h := Module.depth_le_of_ringEquiv e.symm (I.map (e : A →+* B))
  rwa [Ideal.map_map, show ((e.symm : B →+* A).comp (e : A →+* B)) = RingHom.id A from by
    ext a; simp, Ideal.map_id] at h

/-- Isomorphic local rings have the same depth. -/
theorem Module.depth_self_eq_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) :
    Module.depth A (IsLocalRing.maximalIdeal A) A =
      Module.depth B (IsLocalRing.maximalIdeal B) B := by
  rw [Module.depth_eq_of_ringEquiv e (IsLocalRing.maximalIdeal A)]
  congr 1
  exact IsLocalRing.map_ringEquiv_maximalIdeal e
