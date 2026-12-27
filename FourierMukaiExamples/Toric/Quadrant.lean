/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Toric.Scheme.Refinement

/-!
# The first quadrant of the plane and its subdivision by the diagonal

The faces of the first quadrant `σ` of the plane form a fan `Δ`.  The character $u = x - y$ cuts it
along the diagonal.  The fan $Δ_u$ is a refinement of `Δ` different from `Δ`, and it gives a
morphism $X_{Δ_u} → X_Δ$ of toric schemes; here $X_Δ$ is the affine plane.  The hypotheses of the
results of `FourierMukai/Toric/` ([Lan26m, Appendix B]) are thus satisfied in a case where the
refinement is not the fan itself.

## Main results

* `FourierMukai.Toric.isRationalCone_quadrant`: the first quadrant is a rational cone.
* `FourierMukai.Toric.quadrant_notMem_cutFan`: the refinement does not contain the quadrant.

## References

* [Lan26m] P. Lank, Appendix B.
-/

open AlgebraicGeometry PointedCone
open scoped TensorProduct

namespace FourierMukai.Toric

/-- The first quadrant: the elements on which both coordinates of $ℤ^2$ are nonnegative. -/
def quadrant : PointedCone ℚ (ℚ ⊗[ℤ] Module.Dual ℤ (ℤ × ℤ)) :=
  signedHalfSpace (1, 0) 1 ⊓ signedHalfSpace (0, 1) 1

theorem mem_quadrant {v : ℚ ⊗[ℤ] Module.Dual ℤ (ℤ × ℤ)} : v ∈ quadrant ↔
    0 ≤ characterPairing ℚ ((1, 0) : ℤ × ℤ) v ∧ 0 ≤ characterPairing ℚ ((0, 1) : ℤ × ℤ) v :=
  Submodule.mem_inf.trans (and_congr mem_signedHalfSpace_one mem_signedHalfSpace_one)

theorem isRationalCone_quadrant : IsRationalCone quadrant := by
  refine isRationalCone_iff.2 ⟨fun v hv h0 hv' ↦ h0 (ext_characterPairing fun m ↦ ?_),
    {(1, 0), (0, 1)}, fun v ↦ by simp [mem_quadrant]⟩
  obtain ⟨h1, h2⟩ := mem_quadrant.1 hv
  obtain ⟨h3, h4⟩ := mem_quadrant.1 hv'
  rw [map_neg, neg_nonneg] at h3 h4
  have hm : m = m.1 • (1, 0) + m.2 • (0, 1) := by ext <;> simp
  rw [hm, map_add, map_zsmul, map_zsmul]
  simp [h1.antisymm' h3, h2.antisymm' h4]

/-- The fan of the faces of the first quadrant. -/
instance isFan_faces_quadrant : IsFan {τ | τ.IsFaceOf quadrant} :=
  isRationalCone_quadrant.isFan_setOf_isFaceOf

/-- The refinement by the diagonal does not contain the quadrant. -/
theorem quadrant_notMem_cutFan :
    quadrant ∉ cutFan {τ | τ.IsFaceOf quadrant} ((1, -1) : ℤ × ℤ) := by
  rintro ⟨σ, -, s, h⟩
  have h1 : quadrant ≤ signedHalfSpace ((1, -1) : ℤ × ℤ) s := h ▸ inf_le_right
  have h2 := h1 (x := (1 : ℚ) ⊗ₜ[ℤ] LinearMap.fst ℤ ℤ ℤ) (by simp [mem_quadrant])
  have h3 := h1 (x := (1 : ℚ) ⊗ₜ[ℤ] LinearMap.snd ℤ ℤ ℤ) (by simp [mem_quadrant])
  obtain rfl | rfl | rfl := s.trichotomy
  · norm_num at h2
  · norm_num at h2
  · norm_num at h3

/-- The morphism of toric schemes given by the subdivision of the quadrant by the diagonal. -/
noncomputable example : toricScheme ℤ (cutFan {τ | τ.IsFaceOf quadrant} ((1, -1) : ℤ × ℤ)) ⟶
    toricScheme ℤ {τ | τ.IsFaceOf quadrant} :=
  toricScheme.map ℤ (isRefinement_cutFan _ _)

end FourierMukai.Toric
