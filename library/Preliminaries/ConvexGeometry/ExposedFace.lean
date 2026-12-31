/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Geometry.Convex.Cone.Face.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Faces of a cone defined by finitely many inequalities

A linear form that is nonnegative on a cone cuts out a face.  For a cone defined by finitely many
linear inequalities every face arises in this way, from the sum of some of the linear forms.

## Main results

* `PointedCone.IsFaceOf.of_forall_mem_iff`: a nonnegative linear form cuts out a face.
* `PointedCone.IsFaceOf.exists_subset_forall_mem_iff`: every face of a cone defined by finitely many
  inequalities is cut out by a sum of some of the linear forms.
* `PointedCone.IsFaceOf.finite_setOf`: such a cone has finitely many faces.

## Tags

cone, face, exposed face
-/

@[expose] public section

namespace PointedCone.IsFaceOf

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] {C F : PointedCone K V}

/-- The elements of a cone on which a linear form that is nonnegative on the cone vanishes are a
face of the cone. -/
theorem of_forall_mem_iff (f : V →ₗ[K] K) (hf : ∀ v ∈ C, 0 ≤ f v)
    (hF : ∀ v, v ∈ F ↔ v ∈ C ∧ f v = 0) : F.IsFaceOf C where
  le v hv := ((hF v).1 hv).1
  mem_of_smul_add_mem {x y a} hx hy ha h := by
    refine (hF x).2 ⟨hx, ?_⟩
    have h1 := ((hF _).1 h).2
    rw [map_add, map_smul, smul_eq_mul] at h1
    have h2 := mul_nonneg ha.le (hf x hx)
    have h3 := hf y hy
    exact (mul_eq_zero.1 (by linarith : a * f x = 0)).resolve_left ha.ne'

/-- A linear form that is nonnegative and not zero on `F` is positive at an element of `F`. -/
private theorem exists_pos_of_not_forall_eq_zero {f : V →ₗ[K] K} (h0 : ∀ v ∈ F, 0 ≤ f v)
    (h : ¬ ∀ v ∈ F, f v = 0) : ∃ v ∈ F, 0 < f v := by
  push Not at h
  obtain ⟨w, hw, h⟩ := h
  exact ⟨w, hw, lt_of_le_of_ne (h0 w hw) h.symm⟩

/-- A linear form that is nonnegative on the terms of a sum is at least its value at each term. -/
private theorem mul_le_apply_sum_smul {ι : Type*} {s : Finset ι} {f : V →ₗ[K] K} {c : ι → K}
    {w : ι → V} (h : ∀ j ∈ s, 0 ≤ f (c j • w j)) {i : ι} (hi : i ∈ s) :
    c i * f (w i) ≤ f (∑ j ∈ s, c j • w j) := by
  simpa only [map_sum, map_smul, smul_eq_mul] using
    Finset.single_le_sum (f := fun j ↦ f (c j • w j)) h hi

/-- Let `C` be the cone where finitely many linear forms are nonnegative.  Every face of `C` is the
set of the elements of `C` on which the sum of some of the linear forms vanishes. -/
theorem exists_subset_forall_mem_iff {ι : Type*} {s : Finset ι} {f : ι → V →ₗ[K] K}
    (hC : ∀ v, v ∈ C ↔ ∀ i ∈ s, 0 ≤ f i v) (hF : F.IsFaceOf C) :
    ∃ t ⊆ s, ∀ v, v ∈ F ↔ v ∈ C ∧ (∑ i ∈ t, f i) v = 0 := by
  classical
  let t := s.filter fun i ↦ ∀ v ∈ F, f i v = 0
  have hts : t ⊆ s := Finset.filter_subset _ _
  refine ⟨t, hts, fun v ↦ ⟨fun hv ↦ ⟨hF.le hv, ?_⟩, fun ⟨hv, h0⟩ ↦ ?_⟩⟩
  · rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.1 hi).2 v hv
  have h1 : ∀ i ∈ t, f i v = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
    (hC v).1 hv j (hts hj)).1 ((LinearMap.sum_apply t f v).symm.trans h0)
  have h2 (i) : ∃ w ∈ F, i ∈ s \ t → 0 < f i w := by
    by_cases hi : i ∈ s \ t
    · obtain ⟨his, hit⟩ := Finset.mem_sdiff.1 hi
      obtain ⟨w, hw, h⟩ := exists_pos_of_not_forall_eq_zero (fun v hv ↦ (hC v).1 (hF.le hv) i his)
        fun h ↦ hit (Finset.mem_filter.2 ⟨his, h⟩)
      exact ⟨w, hw, fun _ ↦ h⟩
    · exact ⟨0, zero_mem _, fun h ↦ absurd h hi⟩
  choose w hwF hw using h2
  let x := ∑ i ∈ s \ t, (|f i v| / f i (w i)) • w i
  have hc (i) (hi : i ∈ s \ t) : 0 ≤ |f i v| / f i (w i) := div_nonneg (abs_nonneg _) (hw i hi).le
  have hx : x ∈ F := sum_mem fun i hi ↦ smul_mem _ (hc i hi) (hwF i)
  have h3 : x - v ∈ C := (hC _).2 fun i hi ↦ by
    rw [map_sub]
    by_cases hit : i ∈ t
    · rw [h1 i hit, (Finset.mem_filter.1 hit).2 x hx, sub_zero]
    · have hi' : i ∈ s \ t := Finset.mem_sdiff.2 ⟨hi, hit⟩
      have h4 : |f i v| / f i (w i) * f i (w i) ≤ f i x := mul_le_apply_sum_smul
        (fun j hj ↦ (hC _).1 (smul_mem _ (hc j hj) (hF.le (hwF j))) i hi) hi'
      rw [div_mul_cancel₀ _ (hw i hi').ne'] at h4
      linarith [le_abs_self (f i v)]
  refine hF.mem_of_smul_add_mem (a := 1) hv h3 one_pos ?_
  rwa [one_smul, add_sub_cancel]

/-- A cone defined by finitely many inequalities has finitely many faces. -/
theorem finite_setOf {ι : Type*} {s : Finset ι} {f : ι → V →ₗ[K] K}
    (hC : ∀ v, v ∈ C ↔ ∀ i ∈ s, 0 ≤ f i v) : {F : PointedCone K V | F.IsFaceOf C}.Finite := by
  have h (F : PointedCone K V) : ∃ t ⊆ s, F.IsFaceOf C →
      ∀ v, v ∈ F ↔ v ∈ C ∧ (∑ i ∈ t, f i) v = 0 := by
    by_cases hF : F.IsFaceOf C
    · obtain ⟨t, hts, ht⟩ := hF.exists_subset_forall_mem_iff hC
      exact ⟨t, hts, fun _ ↦ ht⟩
    · exact ⟨∅, Finset.empty_subset s, fun h ↦ absurd h hF⟩
  choose t hts ht using h
  refine .of_injOn (t := s.powerset) (f := t) (fun F _ ↦ Finset.mem_coe.2
    (Finset.mem_powerset.2 (hts F))) (fun F hF G hG h ↦ ?_) (Finset.finite_toSet _)
  ext v
  rw [ht F hF, ht G hG, h]

end PointedCone.IsFaceOf
