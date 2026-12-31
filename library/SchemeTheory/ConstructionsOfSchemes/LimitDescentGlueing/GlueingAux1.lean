/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitDescentGlueing/GlueingAux1.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Quasi-separatedness from a cover by two quasi-separated opens

A scheme covered by two quasi-separated opens whose intersection is quasi-compact is
quasi-separated.

## Main results

* `AlgebraicGeometry.quasiSeparatedSpace_of_sup`: A scheme covered by two opens, each
  quasi-separated, whose intersection is quasi-compact, is quasi-separated.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

/-- If a scheme is covered by `A` and `B`, where `B` is quasi-separated and `A ⊓ B` is
quasi-compact, then the inclusion of `A` is quasi-compact. -/
private lemma isRetrocompact_of_sup {Y : Scheme.{u}} {A B : Y.Opens} (hAB : A ⊔ B = ⊤)
    (hB : IsQuasiSeparated (B : Set Y)) (hAB' : IsCompact ((A ⊓ B : Y.Opens) : Set Y)) :
    IsRetrocompact (A : Set Y) := by
  intro K hK hKo
  have hloc (x : K) : ∃ V : Y.Opens, IsAffineOpen V ∧ x.1 ∈ V ∧ (V : Set Y) ⊆ K ∧
      (V ≤ A ∨ V ≤ B) := by
    have hV {C : Y.Opens} (hx : x.1 ∈ C) :=
      Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (U := ⟨K, hKo⟩ ⊓ C) ⟨x.2, hx⟩
    rcases (hAB ▸ trivial : x.1 ∈ A ⊔ B) with hx | hx <;> obtain ⟨V, hV, hxV, hle⟩ := hV hx
    exacts [⟨V, hV, hxV, hle.trans inf_le_left, .inl (hle.trans inf_le_right)⟩,
      ⟨V, hV, hxV, hle.trans inf_le_left, .inr (hle.trans inf_le_right)⟩]
  choose V hV hxV hVK hVAB using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x ↦ (V x : Set Y)) (fun x ↦ (V x).isOpen)
    fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxV _⟩
  rw [show (A : Set Y) ∩ K = ⋃ x ∈ t, (A : Set Y) ∩ V x by
    rw [← Set.inter_iUnion₂]
    exact congrArg _ (ht.antisymm (Set.iUnion₂_subset fun x _ ↦ hVK x))]
  refine t.isCompact_biUnion fun x _ ↦ (hVAB x).elim (fun h ↦ ?_) fun h ↦ ?_
  · rw [Set.inter_eq_right.2 h]
    exact (hV x).isCompact
  · have := hB _ _ Set.inter_subset_right (A ⊓ B).isOpen hAB' h (V x).isOpen (hV x).isCompact
    rwa [Set.inter_assoc, Set.inter_eq_right.2 h] at this

/-- A scheme covered by two opens, each quasi-separated, whose intersection is quasi-compact,
is quasi-separated. -/
lemma quasiSeparatedSpace_of_sup {Y : Scheme.{u}} {A B : Y.Opens} (hAB : A ⊔ B = ⊤)
    (hA : IsQuasiSeparated (A : Set Y)) (hB : IsQuasiSeparated (B : Set Y))
    (hAB' : IsCompact ((A ⊓ B : Y.Opens) : Set Y)) :
    QuasiSeparatedSpace Y :=
  .of_isOpenCover (U := fun b : Bool ↦ bif b then A else B) (.mk (by rw [iSup_bool_eq]; exact hAB))
    (Bool.forall_bool.2 ⟨isRetrocompact_of_sup (sup_comm A B ▸ hAB) hA (inf_comm A B ▸ hAB'),
      isRetrocompact_of_sup hAB hB hAB'⟩) (Bool.forall_bool.2 ⟨hB, hA⟩)

end AlgebraicGeometry
