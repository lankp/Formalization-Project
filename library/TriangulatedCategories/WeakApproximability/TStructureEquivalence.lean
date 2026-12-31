/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.PreferredEquivalence.PreferredClass
public import TriangulatedCategories.WeakApproximability.IteratedApproximation
public import TriangulatedCategories.WeakApproximability.Shift

/-!
# Weak-approximation data along an equivalence of `t`-structures

Weak-approximation data at a `t`-structure `t` induce weak-approximation data at any
`t`-structure `t'` equivalent to `t` in Neeman's sense: the generator is unchanged and the
approximation bound grows by the interposition bound.

## Main definitions

* `DCAG.WeakApproximability.WeakApproximationData.rebaseTStructure`: the rebased data.

## References

* A. Neeman, *Bounded t-structures on the category of perfect complexes*, Acta Math. 233 (2024),
  Definition 2.9 (equivalent `t`-structures).
-/

@[expose] public section

namespace DCAG.WeakApproximability.WeakApproximationData

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open DCAG.PreferredEquivalence

universe v u

section TStructureChange

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [CategoryTheory.IsTriangulated C]

/-- Weak approximation data at `t` induce weak approximation data at any
boundedly equivalent `t'`.  The generator is unchanged and the approximation
bound increases by the interposition bound. -/
def rebaseTStructure
    (W : WeakApproximationData.{v} C) (t' : TStructure C)
    (h : TStructureEquivalent W.t t') : WeakApproximationData.{v} C := by
  have h := tStructureEquivalent_iff.mp h
  let N := h.choose
  have hN : 0 < N := h.choose_spec.1
  have h₁ : W.t.le (-N) ≤ t'.le 0 := h.choose_spec.2.1
  have h₂ : t'.le 0 ≤ W.t.le N := h.choose_spec.2.2
  exact
    { G := W.G
      t := t'
      A := W.A + N
      isWeakApproximationData.A_pos := add_pos W.A_pos hN
      isWeakApproximationData.G_compact := W.G_compact
      isWeakApproximationData.G_isZeroDetecting := W.G_isZeroDetecting
      isWeakApproximationData.G_mem_le := by
        have hle := shift_aisle_inclusion h₁ (-(W.A + N))
        rw [show -N - -(W.A + N) = W.A by ring,
          show 0 - -(W.A + N) = W.A + N by ring] at hle
        exact hle W.G W.G_mem_le
      isWeakApproximationData.hom_vanishing := by
        intro Y hY f
        have hle := shift_aisle_inclusion h₂ (W.A + N)
        rw [show 0 - (W.A + N) = -(W.A + N) by ring,
          show N - (W.A + N) = -W.A by ring] at hle
        exact W.hom_vanishing (hle Y hY) f
      isWeakApproximationData.exists_triangle := by
        intro F hF
        obtain ⟨E, D, a, f, b, hT, hE, -, hD⟩ :=
          exists_distTriang_envelope_le_of_le W (h₂ F hF) (m := 2 * N + 1) (by lia)
        have hle := shift_aisle_inclusion h₁ (1 : ℤ)
        rw [zero_sub] at hle
        rw [show N - (2 * N + 1) = -N - 1 by ring] at hD
        exact ⟨E, D, a, f, b, hT, envelope_mono W.G (by lia) (by lia) E hE, hle _ hD⟩ }

/-- The change of the `t`-structure keeps the generator. -/
@[simp] theorem rebaseTStructure_G (W : WeakApproximationData.{v} C) (t' : TStructure C)
    (h : TStructureEquivalent W.t t') : (W.rebaseTStructure t' h).G = W.G :=
  rfl

/-- The `t`-structure after the change is the given one. -/
@[simp] theorem rebaseTStructure_t (W : WeakApproximationData.{v} C) (t' : TStructure C)
    (h : TStructureEquivalent W.t t') : (W.rebaseTStructure t' h).t = t' :=
  rfl

end TStructureChange

end

end DCAG.WeakApproximability.WeakApproximationData
