/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.Fans.Cone
import Mathlib.Tactic.Linarith

/-!
# The interiors of the faces of a rational cone

The interior of a cone consists of its elements at which a linear form that is nonnegative on the
cone is positive unless it vanishes on the cone.  A rational cone is the disjoint union of the
interiors of its faces, and each interior contains a lattice point.

## Main definitions

* `DCAG.Toric.relInterior`: the interior of a cone.

## Main results

* `DCAG.Toric.IsRationalCone.exists_one_tmul_mem_relInterior`: a lattice point in the interior.
* `DCAG.Toric.IsRationalCone.exists_mem_relInterior`: every element of the cone lies in the
  interior of a face.
* `DCAG.Toric.IsRationalCone.mem_relInterior_iff`, `DCAG.Toric.IsRationalCone.face_le_face_iff`:
  the interiors and the order of the faces in terms of $σ^∨ ∩ M$.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 1.

## Tags

rational cone, face, relative interior
-/

@[expose] public section

open PointedCone
open scoped TensorProduct

namespace DCAG.Toric

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : Type*} [AddCommGroup M]

/-- The interior of a cone `τ`: the elements of `τ` at which an element of `M` that is nonnegative
on `τ` is positive, unless it vanishes on `τ`. -/
def relInterior (τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)) : Set (K ⊗[ℤ] Module.Dual ℤ M) :=
  {v | v ∈ τ ∧ ∀ m ∈ dualMonoid τ, characterPairing K m v = 0 →
    ∀ w ∈ τ, characterPairing K m w = 0}

theorem mem_relInterior {τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}
    {v : K ⊗[ℤ] Module.Dual ℤ M} : v ∈ relInterior τ ↔ v ∈ τ ∧ ∀ m ∈ dualMonoid τ,
      characterPairing K m v = 0 → ∀ w ∈ τ, characterPairing K m w = 0 :=
  .rfl

/-- The interior of a rational cone contains a lattice point, the sum of the generators. -/
theorem IsRationalCone.exists_one_tmul_mem_relInterior
    {σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} (hσ : IsRationalCone σ) :
    ∃ a : Module.Dual ℤ M, (1 : K) ⊗ₜ[ℤ] a ∈ relInterior σ := by
  obtain ⟨t, rfl⟩ := hσ.exists_hull_eq
  have ht (w) (hw : w ∈ t) := Submodule.subset_span (R := {c : K // 0 ≤ c})
    (Set.mem_image_of_mem (fun w ↦ (1 : K) ⊗ₜ[ℤ] w) hw)
  refine ⟨∑ w ∈ t, w, ?_, fun m hm h w hw ↦ ?_⟩
  · rw [TensorProduct.tmul_sum]
    exact sum_mem ht
  · rw [TensorProduct.tmul_sum, map_sum, Finset.sum_eq_zero_iff_of_nonneg fun w hw ↦ hm _ (ht w hw)]
      at h
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨w, hw, rfl⟩ := hx; exact h w hw
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx =>
      exact (map_smul (characterPairing K m) (c : K) x).trans (by rw [hx, smul_zero])

variable [Module.Free ℤ M] [Module.Finite ℤ M] {σ τ τ' : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}

/-- A face of a rational cone `σ` consists of the elements of `σ` on which every element of
$σ^∨ ∩ M$ vanishes that vanishes on the face. -/
theorem IsRationalCone.mem_face_iff (hσ : IsRationalCone σ) (h : τ.IsFaceOf σ)
    {v : K ⊗[ℤ] Module.Dual ℤ M} : v ∈ τ ↔ v ∈ σ ∧ ∀ m ∈ dualMonoid σ,
      (∀ w ∈ τ, characterPairing K m w = 0) → characterPairing K m v = 0 := by
  refine ⟨fun hv ↦ ⟨h.le hv, fun m _ hm ↦ hm v hv⟩, fun ⟨hv, h1⟩ ↦ ?_⟩
  obtain ⟨m, hm, rfl⟩ := hσ.isFaceOf_iff.1 h
  have h2 := h1 m hm fun w hw ↦ le_antisymm (hw.2.2 (by decide)) (hw.2.1 (by decide))
  exact ⟨hv, fun _ ↦ h2.ge, fun _ ↦ h2.le⟩

/-- The interior of a face in terms of the elements of $σ^∨ ∩ M$. -/
theorem IsRationalCone.mem_relInterior_iff (hσ : IsRationalCone σ) (h : τ.IsFaceOf σ)
    {v : K ⊗[ℤ] Module.Dual ℤ M} : v ∈ relInterior τ ↔ v ∈ σ ∧ ∀ m ∈ dualMonoid σ,
      (characterPairing K m v = 0 ↔ ∀ w ∈ τ, characterPairing K m w = 0) := by
  refine ⟨fun hv ↦ ⟨h.le hv.1, fun m hm ↦ ⟨hv.2 m (dualMonoid_anti h.le hm), fun h ↦ h v hv.1⟩⟩,
    fun ⟨hv, h1⟩ ↦ ⟨(hσ.mem_face_iff h).2 ⟨hv, fun m hm ↦ (h1 m hm).2⟩, fun n hn h0 ↦ ?_⟩⟩
  obtain ⟨u, hu, rfl⟩ := hσ.isFaceOf_iff.1 h
  obtain ⟨m, hm, p, rfl⟩ := (hσ.mem_dualMonoid_inf_iff hu).1 hn
  have h2 (w) (hw : w ∈ σ ⊓ signedHalfSpace u 0) : characterPairing K u w = 0 :=
    le_antisymm (hw.2.2 (by decide)) (hw.2.1 (by decide))
  have h3 (w) (hw : characterPairing K u w = 0) :
      characterPairing K (m - p • u) w = characterPairing K m w := by simp [hw]
  rw [h3 v ((h1 u hu).2 h2)] at h0
  exact fun w hw ↦ (h3 w (h2 w hw)).trans ((h1 m hm).1 h0 w hw)

/-- Every element of a rational cone lies in the interior of a face. -/
theorem IsRationalCone.exists_mem_relInterior (hσ : IsRationalCone σ)
    {v : K ⊗[ℤ] Module.Dual ℤ M} (hv : v ∈ σ) :
    ∃ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M), τ.IsFaceOf σ ∧ v ∈ relInterior τ := by
  classical
  have hfg : AddSubmonoid.FG (dualMonoid σ) := hσ.fg_dualMonoid
  obtain ⟨s, hs⟩ : ∃ s : Finset M, AddSubmonoid.closure (s : Set M) = dualMonoid σ := by
    obtain ⟨s, hs, hf⟩ := (AddSubmonoid.fg_iff _).1 hfg
    exact ⟨hf.toFinset, by simpa using hs⟩
  have hsσ (m) (hm : m ∈ s) : m ∈ dualMonoid σ := hs ▸ AddSubmonoid.subset_closure hm
  let u := ∑ m ∈ s with characterPairing K m v = 0, m
  have hu : u ∈ dualMonoid σ := sum_mem fun m hm ↦ hsσ m (Finset.mem_filter.1 hm).1
  have h1 : (σ ⊓ signedHalfSpace u 0).IsFaceOf σ := hσ.isFaceOf_iff.2 ⟨u, hu, rfl⟩
  have huv : characterPairing K u v = 0 := by
    simp only [u, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun m hm ↦ (Finset.mem_filter.1 hm).2
  refine ⟨_, h1, (hσ.mem_relInterior_iff h1).2 ⟨hv, fun m hm ↦ ⟨fun h0 w hw ↦ ?_, fun h ↦
    h v ⟨hv, fun _ ↦ huv.ge, fun _ ↦ huv.le⟩⟩⟩⟩
  have h2 : ∀ m ∈ s, characterPairing K m v = 0 → characterPairing K m w = 0 := by
    have h3 : characterPairing K u w = 0 := le_antisymm (hw.2.2 (by decide)) (hw.2.1 (by decide))
    simp only [u, map_sum, LinearMap.sum_apply] at h3
    rw [Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦ hsσ m (Finset.mem_filter.1 hm).1 w hw.1] at h3
    exact fun m hm h ↦ h3 m (Finset.mem_filter.2 ⟨hm, h⟩)
  rw [← hs] at hm
  induction hm using AddSubmonoid.closure_induction with
  | mem m hm => exact h2 m hm h0
  | zero => simp
  | add m n hm hn h4 h5 =>
    have h6 : 0 ≤ characterPairing K m v := (hs ▸ hm : m ∈ dualMonoid σ) v hv
    have h7 : 0 ≤ characterPairing K n v := (hs ▸ hn : n ∈ dualMonoid σ) v hv
    rw [map_add, LinearMap.add_apply] at h0 ⊢
    rw [h4 (by linarith), h5 (by linarith), add_zero]

/-- Of two faces of a rational cone the first is contained in the second if the elements of
$σ^∨ ∩ M$ that vanish on the second vanish on the first. -/
theorem IsRationalCone.face_le_face_iff (hσ : IsRationalCone σ) (h : τ.IsFaceOf σ)
    (h' : τ'.IsFaceOf σ) : τ' ≤ τ ↔ ∀ m ∈ dualMonoid σ,
      (∀ w ∈ τ, characterPairing K m w = 0) → ∀ w ∈ τ', characterPairing K m w = 0 :=
  ⟨fun hle _ _ h1 w hw ↦ h1 w (hle hw), fun h1 w hw ↦
    (hσ.mem_face_iff h).2 ⟨h'.le hw, fun m hm h2 ↦ h1 m hm h2 w hw⟩⟩

/-- Every face of a rational cone `σ` consists of the elements of `σ` on which some element of
$σ^∨ ∩ M$ vanishes. -/
theorem IsRationalCone.exists_mem_dualMonoid_forall_mem_iff (hσ : IsRationalCone σ)
    (hτ : τ.IsFaceOf σ) : ∃ m ∈ dualMonoid σ, ∀ v, v ∈ τ ↔ v ∈ σ ∧ characterPairing K m v = 0 := by
  obtain ⟨t, ht⟩ := hσ.exists_hull_eq
  obtain ⟨a, ha⟩ := exists_finset_mem_hull_iff_forall_nonneg' K t
  rw [ht] at ha
  obtain ⟨b, hba, hb⟩ := hτ.exists_subset_forall_mem_iff ha
  exact ⟨∑ u ∈ b, u, sum_mem fun u hu v hv ↦ (ha v).1 hv u (hba hu), fun v ↦ by
    rw [hb, map_sum]⟩

end DCAG.Toric
