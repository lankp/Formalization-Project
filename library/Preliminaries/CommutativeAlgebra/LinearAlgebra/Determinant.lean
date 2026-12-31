/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.Determinant

/-!
# Alternating maps and determinants

## Main results

* `AlternatingMap.apply_eq_det_smul`: an alternating map with values in a module is the determinant
  with respect to a basis times its value at this basis.

## Tags

alternating map, determinant
-/

public section

open Module

/-- An alternating map `f` with values in a module satisfies $f(v) = \det_e(v) f(e)$ for every basis
`e`. -/
theorem AlternatingMap.apply_eq_det_smul {R M N ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M]
    [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι] (e : Basis ι R M)
    (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) : f v = e.det v • f e := by
  have h : f = (LinearMap.toSpanSingleton R N (f e)).compAlternatingMap e.det := by
    refine Basis.ext_alternating e fun i h ↦ ?_
    let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change f (e ∘ σ) = e.det (e ∘ σ) • f e
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Basis.det_self]
    simp [Units.smul_def, Int.cast_smul_eq_zsmul]
  exact congr($h v)
