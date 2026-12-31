/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Faces of dimension one

## Main results

* `PointedCone.IsFaceOf.hull_singleton_eq`: a face of dimension one of a salient cone is the ray
  through each of its nonzero elements.

## Tags

convex cone, face, extreme ray
-/

public section

open Module PointedCone

/-- A face of dimension one of a salient cone is the ray through each of its nonzero elements. -/
theorem PointedCone.IsFaceOf.hull_singleton_eq {K V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] {C F : PointedCone K V}
    (hC : (C : ConvexCone K V).Salient) (hF : F.IsFaceOf C)
    (h : finrank K (Submodule.span K (F : Set V)) = 1) {x : V} (hx : x ∈ F) (hx0 : x ≠ 0) :
    hull K {x} = F := by
  refine le_antisymm (Submodule.span_le.2 (Set.singleton_subset_iff.2 hx)) fun y hy ↦ ?_
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨x, Submodule.subset_span hx⟩ : Submodule.span K (F : Set V)) (by simpa using hx0)).1 h
      ⟨y, Submodule.subset_span hy⟩
  replace hc : c • x = y := congrArg Subtype.val hc
  rcases le_or_gt 0 c with h0 | h0
  · exact Submodule.mem_span_singleton.2 ⟨⟨c, h0⟩, hc⟩
  · have hy0 : y ≠ 0 := hc ▸ smul_ne_zero h0.ne hx0
    refine absurd ?_ (hC y (hF.le hy) hy0)
    have : -y = (-c) • x := by rw [neg_smul, hc]
    rw [this]
    exact C.smul_mem (neg_nonneg.2 h0.le) (hF.le hx)
