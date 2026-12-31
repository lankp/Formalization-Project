/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/ExteriorPower/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.DeRham.Basic

/-!
# Exterior powers and base change

## Main definitions

* `ExteriorAlgebra.exteriorPowerBaseChange`: the isomorphism `A ⊗_R ⋀ⁿ_R(M) ≃ₗ[A] ⋀ⁿ_A(A ⊗_R M)`.
* `ExteriorAlgebra.exteriorPowerBaseChangeAlt`, `ExteriorAlgebra.exteriorPowerBaseChangeMap`: the
  alternating map `v ↦ (1 ⊗ v 0) ∧ ⋯ ∧ (1 ⊗ v (n-1))` and the linear map on `⋀ⁿ_R(M)`.

## Main results

* `ExteriorAlgebra.isBaseChange_exteriorPowerBaseChangeMap`: `⋀ⁿ_A(A ⊗_R M)` is the base change of
  `⋀ⁿ_R(M)`.
* `ExteriorAlgebra.exteriorPowerBaseChange_tmul_ιMulti`: the value on `a ⊗ (m₁ ∧ ⋯ ∧ mₙ)`.

## References

* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open scoped TensorProduct

namespace ExteriorAlgebra

variable (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
  (M : Type*) [AddCommGroup M] [Module R M]

/-- The `R`-alternating map `v ↦ (1 ⊗ v 0) ∧ ⋯ ∧ (1 ⊗ v (n-1))` with values in the `n`-th
exterior power of the base change. -/
noncomputable def exteriorPowerBaseChangeAlt (n : ℕ) :
    M [⋀^Fin n]→ₗ[R] ↥(⋀[A]^n (A ⊗[R] M)) where
  toMultilinearMap :=
    ((exteriorPower.ιMulti A n).toMultilinearMap.restrictScalars R).compLinearMap
      fun _ ↦ TensorProduct.mk R A M 1
  map_eq_zero_of_eq' _v _i _j hv hij :=
    (exteriorPower.ιMulti A n).map_eq_zero_of_eq _
      (congrArg (fun m ↦ (1 : A) ⊗ₜ[R] m) hv) hij

/-- The `R`-linear map `⋀ⁿ_R(M) → ⋀ⁿ_A(A ⊗_R M)` induced by the alternating map. -/
noncomputable def exteriorPowerBaseChangeMap (n : ℕ) :
    ↥(⋀[R]^n M) →ₗ[R] ↥(⋀[A]^n (A ⊗[R] M)) :=
  exteriorPower.alternatingMapLinearEquiv (exteriorPowerBaseChangeAlt R A M n)

/-- The induced map sends `m₁ ∧ ⋯ ∧ mₙ` to `(1 ⊗ m₁) ∧ ⋯ ∧ (1 ⊗ mₙ)`. -/
@[simp]
theorem exteriorPowerBaseChangeMap_ιMulti (n : ℕ) (v : Fin n → M) :
    exteriorPowerBaseChangeMap R A M n (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti A n fun i ↦ (1 : A) ⊗ₜ[R] v i :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

/-- The `n`-th exterior power of the base change is the base change of the `n`-th exterior power. -/
theorem isBaseChange_exteriorPowerBaseChangeMap (n : ℕ) :
    IsBaseChange A (exteriorPowerBaseChangeMap R A M n) :=
  DeRhamBaseChange.isBaseChange_exteriorPower
    (TensorProduct.isBaseChange (R := R) (M := M) (S := A)) _
    (exteriorPowerBaseChangeMap_ιMulti R A M n)

/-- For a commutative `R`-algebra `A` and an `R`-module `M`, the base change of the `n`-th exterior
power of `M` is the `n`-th exterior power of the base change of `M`. -/
noncomputable def exteriorPowerBaseChange (n : ℕ) :
    A ⊗[R] ↥(⋀[R]^n M) ≃ₗ[A] ↥(⋀[A]^n (A ⊗[R] M)) :=
  (isBaseChange_exteriorPowerBaseChangeMap R A M n).equiv

/-- The degreewise comparison carries `a ⊗ x` to `a` times the image of `x` under
`ExteriorAlgebra.exteriorPowerBaseChangeMap`. -/
theorem exteriorPowerBaseChange_tmul (n : ℕ) (a : A) (x : ↥(⋀[R]^n M)) :
    exteriorPowerBaseChange R A M n (a ⊗ₜ[R] x) =
      a • exteriorPowerBaseChangeMap R A M n x :=
  (isBaseChange_exteriorPowerBaseChangeMap R A M n).equiv_tmul a x

/-- The comparison carries `a ⊗ (m₁ ∧ ⋯ ∧ mₙ)` to `a • ((1 ⊗ m₁) ∧ ⋯ ∧ (1 ⊗ mₙ))`. -/
theorem exteriorPowerBaseChange_tmul_ιMulti (n : ℕ) (a : A) (v : Fin n → M) :
    exteriorPowerBaseChange R A M n (a ⊗ₜ[R] exteriorPower.ιMulti R n v) =
      a • exteriorPower.ιMulti A n fun i ↦ (1 : A) ⊗ₜ[R] v i := by
  rw [exteriorPowerBaseChange_tmul, exteriorPowerBaseChangeMap_ιMulti]

end ExteriorAlgebra
