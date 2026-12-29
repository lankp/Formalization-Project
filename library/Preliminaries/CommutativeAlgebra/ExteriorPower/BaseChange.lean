/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/ExteriorPower/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.DeRham.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseExteriorSymmetricAlgebra
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk

/-!
# Exterior powers commute with base change

Let `R` be a commutative ring, `A` a commutative `R`-algebra and `M` an `R`-module. This file
proves

`A ⊗_R ⋀ⁿ_R(M) ≅ ⋀ⁿ_A(A ⊗_R M)`,

the exterior counterpart of `SymmetricAlgebra.symmetricPowerBaseChange`, together with the
equation pinning it down on wedges of generators and its naturality in the algebra `A`.

## Main definitions

* `ExteriorAlgebra.exteriorPowerBaseChangeAlt`: the `R`-alternating map
  `v ↦ (1 ⊗ v 0) ∧ ⋯ ∧ (1 ⊗ v (n-1))` with values in `⋀ⁿ_A(A ⊗_R M)`.
* `ExteriorAlgebra.exteriorPowerBaseChangeMap`: the induced `R`-linear map
  `⋀ⁿ_R(M) → ⋀ⁿ_A(A ⊗_R M)`.
* `ExteriorAlgebra.exteriorPowerBaseChange`: **the degreewise comparison
  `A ⊗_R ⋀ⁿ_R(M) ≃ₗ[A] ⋀ⁿ_A(A ⊗_R M)`.**

## Main results

* `ExteriorAlgebra.isBaseChange_exteriorPowerBaseChangeMap`: the induced map exhibits
  `⋀ⁿ_A(A ⊗_R M)` as the base change of `⋀ⁿ_R(M)`, which is what makes the comparison an
  isomorphism.
* `ExteriorAlgebra.exteriorPowerBaseChange_tmul_ιMulti`: the comparison carries
  `a ⊗ (m₁ ∧ ⋯ ∧ mₙ)` to `a · ((1 ⊗ m₁) ∧ ⋯ ∧ (1 ⊗ mₙ))`. Since those wedges span
  (`exteriorPower.ιMulti_span`), this pins the comparison down.

## Implementation notes

Unlike the symmetric case, the degreewise statement is not obtained by restricting an
algebra-level comparison to a graded summand, but from the universal property directly:
`DeRhamBaseChange.isBaseChange_exteriorPower` says that a degree-`n` map compatible with
`exteriorPower.ιMulti` and with a base change in degree one is itself a base change, because an
alternating `R`-multilinear map on `M` extends uniquely to an alternating `A`-multilinear map on
`A ⊗_R M`. The degree-one input is `TensorProduct.isBaseChange`.

Hence no flatness and no characteristic hypothesis appears: the square-zero relation
is never manipulated, only the alternating-map universal property is used.

**The ℤ-graded reading.** `ExteriorAlgebra.intPiece R M (n : ℤ)` is `⋀[R]^n M` definitionally
for `n ≥ 0` (`ExteriorAlgebra.intPiece_natCast`); `ExteriorAlgebra.intPieceBaseChange` states the
comparison in that spelling, in which the modules on the two sides are syntactically equal.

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
      fun _ => TensorProduct.mk R A M 1
  map_eq_zero_of_eq' _v _i _j hv hij :=
    (exteriorPower.ιMulti A n).map_eq_zero_of_eq _
      (congrArg (fun m => (1 : A) ⊗ₜ[R] m) hv) hij

/-- The `R`-linear map `⋀ⁿ_R(M) → ⋀ⁿ_A(A ⊗_R M)` induced by the alternating map. -/
noncomputable def exteriorPowerBaseChangeMap (n : ℕ) :
    ↥(⋀[R]^n M) →ₗ[R] ↥(⋀[A]^n (A ⊗[R] M)) :=
  exteriorPower.alternatingMapLinearEquiv (exteriorPowerBaseChangeAlt R A M n)

/-- The induced map sends `m₁ ∧ ⋯ ∧ mₙ` to `(1 ⊗ m₁) ∧ ⋯ ∧ (1 ⊗ mₙ)`. -/
@[simp]
theorem exteriorPowerBaseChangeMap_ιMulti (n : ℕ) (v : Fin n → M) :
    exteriorPowerBaseChangeMap R A M n (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti A n fun i => (1 : A) ⊗ₜ[R] v i :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

/-- **The `n`-th exterior power of the base change is the base change of the `n`-th exterior
power.** -/
theorem isBaseChange_exteriorPowerBaseChangeMap (n : ℕ) :
    IsBaseChange A (exteriorPowerBaseChangeMap R A M n) :=
  DeRhamBaseChange.isBaseChange_exteriorPower
    (TensorProduct.isBaseChange (R := R) (M := M) (S := A)) _
    (exteriorPowerBaseChangeMap_ιMulti R A M n)

/-- **The exterior powers commute with base change.** For a commutative `R`-algebra `A` and an
`R`-module `M`, the base change of the `n`-th exterior power of `M` is the `n`-th exterior power
of the base change of `M`. -/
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
      a • exteriorPower.ιMulti A n fun i => (1 : A) ⊗ₜ[R] v i := by
  rw [exteriorPowerBaseChange_tmul, exteriorPowerBaseChangeMap_ιMulti]

end ExteriorAlgebra

end
