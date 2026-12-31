/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Preliminaries.Tags.Attribute
public import SchemeTheory.ToricSchemes.RayGenerator

import Preliminaries.ConvexGeometry.OneDimensionalFace

/-!
# The rays of a rational cone

A ray of a cone is a face of dimension one. The rays of a strongly convex rational cone are the rays
through its ray generators.

## Main results

* `DCAG.Toric.IsRationalCone.existsUnique_isRayGenerator`: every ray of a rational cone has
  exactly one ray generator.

## References

* [CLS11] D. A. Cox, J. B. Little, H. K. Schenck, *Toric varieties*, Amer. Math. Soc. (2011).

## Tags

rational cone, face, ray generator, toric variety
-/

public section

open Module PointedCone
open scoped TensorProduct

namespace DCAG.Toric

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : Type*} [AddCommGroup M]
  {σ F : PointedCone K (K ⊗[ℤ] Dual ℤ M)}

/-- **Definition 5.3 (ray generators)**.

Source statement: "the points of $\operatorname{X}_\ast(T)$ on a ray of $\sigma$ form a semigroup
with a unique generator $w$."

**Every ray of a rational cone has exactly one ray generator** [CLS11, p. 29]. A face `F` of
dimension one of a strongly convex rational cone is the ray through a lattice point `w` which
generates the semigroup of the lattice points on `F`, and `w` is unique. -/
@[paper Lan26n "5.3" "(the generator of a ray)"]
theorem IsRationalCone.existsUnique_isRayGenerator (hσ : IsRationalCone σ) (hF : F.IsFaceOf σ)
    (h : finrank K (Submodule.span K (F : Set (K ⊗[ℤ] Dual ℤ M))) = 1) :
    ∃! w : Dual ℤ M, IsRayGenerator σ w ∧ hull K {(1 : K) ⊗ₜ[ℤ] w} = F := by
  obtain ⟨t, ht, hσt⟩ := hσ.exists_finset_isRayGenerator
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ F, x ≠ 0 := by
    by_contra h0
    push Not at h0
    rw [Submodule.span_eq_bot.2 h0, finrank_bot] at h
    exact zero_ne_one h
  obtain ⟨_, ⟨w, hw, rfl⟩, hwF⟩ := (hσt.symm ▸ hF).exists_mem_of_mem_hull hx hx0
  have hw' := (ht w).1 hw
  have hw0 : (1 : K) ⊗ₜ[ℤ] w ≠ 0 := fun h0 ↦
    hw'.ne_zero (one_tmul_injective K M (h0.trans (TensorProduct.tmul_zero _ _).symm))
  have hray := hF.hull_singleton_eq hσ.salient h hwF hw0
  refine ⟨w, ⟨hw', hray⟩, fun v ⟨hv, hvF⟩ ↦ ?_⟩
  refine eq_of_mem_hull_singleton hv.ne_zero hv.exists_eq_nsmul hw'.exists_eq_nsmul ?_
  rw [hray, ← hvF]
  exact Submodule.mem_span_singleton_self _

end DCAG.Toric
