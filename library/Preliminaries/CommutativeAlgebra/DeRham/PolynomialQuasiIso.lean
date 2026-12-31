/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DeRham/PolynomialQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior powers of an isomorphism

## Main definitions

* `exteriorPower.mapEquiv`: the isomorphism of exterior powers of a linear isomorphism.

## References

* [Stacks 0FUI](https://stacks.math.columbia.edu/tag/0FUI), the Poincaré lemma
-/

@[expose] public section

open Function Polynomial

open scoped TensorProduct

noncomputable section

universe u

namespace exteriorPower

section WedgeLeft

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The exterior power of a linear equivalence. -/
def mapEquiv (e : M ≃ₗ[R] N) (n : ℕ) : ⋀[R]^n M ≃ₗ[R] ⋀[R]^n N :=
  LinearEquiv.ofLinearMap (map n e.toLinearMap) (map n e.symm.toLinearMap)
    (by rw [← map_comp]; simp) (by rw [← map_comp]; simp)

/-- `exteriorPower.mapEquiv e n` acts as `exteriorPower.map n e`. -/
@[simp]
theorem mapEquiv_apply (e : M ≃ₗ[R] N) (n : ℕ) (x : ↥(⋀[R]^n M)) :
    mapEquiv e n x = map n e.toLinearMap x := rfl

/-- The inverse of `exteriorPower.mapEquiv e n` acts as `exteriorPower.map n e.symm`. -/
@[simp]
theorem mapEquiv_symm_apply (e : M ≃ₗ[R] N) (n : ℕ) (y : ↥(⋀[R]^n N)) :
    (mapEquiv e n).symm y = map n e.symm.toLinearMap y := rfl

end WedgeLeft

end exteriorPower
