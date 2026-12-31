/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/ModuleBaseChangePushout.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.PushoutTensor

/-!
# Base change of a module along a pushout of rings

## Main results

* `Algebra.IsPushout.bijective_liftBaseChange`: let `S' = R' ⊗_R S` and let `N` be the base change
  to `S'` of an `S`-module `M`. Then `R' ⊗_R M → N` is bijective.
-/

@[expose] public section

open TensorProduct

universe u

namespace Algebra.IsPushout

variable {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  [Algebra R S] [Algebra R R'] [Algebra S S'] [Algebra R' S'] [Algebra R S']
  [IsScalarTower R S S'] [IsScalarTower R R' S'] [h : Algebra.IsPushout R S R' S']
  {M N : Type*} [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
  [AddCommGroup N] [Module S' N] [Module S N] [Module R' N] [Module R N]
  [IsScalarTower S S' N] [IsScalarTower R' S' N] [IsScalarTower R R' N] [IsScalarTower R S N]

/-- The comparison `M ⊗_S S' ≃ M ⊗_R R'` of `IsBaseChange.tensorEquiv` sends `m ⊗ (r : R')` to
`m ⊗ r`, where `R' ⟶ S'` is the right-hand side of the pushout square. -/
private theorem tensorEquiv_tmul_algebraMap (m : M) (r : R') :
    h.out.tensorEquiv M (m ⊗ₜ[S] (algebraMap R' S' r)) = m ⊗ₜ[R] r := by
  have hr : (algebraMap R' S' r) = (IsScalarTower.toAlgHom R R' S').toLinearMap r := rfl
  rw [hr, IsBaseChange.tensorEquiv, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
    IsBaseChange.equiv_symm_apply, AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

/-- If `N` is the base change of `M` from `S` to `S'`, the comparison `R' ⊗_R M ⟶ N` of the
left-hand side of the square is bijective. -/
theorem bijective_liftBaseChange (ℓ : M →ₗ[S] N) (hℓ : IsBaseChange S' ℓ) :
    Function.Bijective (LinearMap.liftBaseChange R' (ℓ.restrictScalars R)) := by
  have hcomp : ∀ x : R' ⊗[R] M,
      LinearMap.liftBaseChange R' (ℓ.restrictScalars R) x =
        hℓ.equiv (_root_.TensorProduct.comm S M S'
          ((h.out.tensorEquiv M).symm (_root_.TensorProduct.comm R R' M x))) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r m =>
      rw [LinearMap.liftBaseChange_tmul, LinearMap.restrictScalars_apply,
        _root_.TensorProduct.comm_tmul,
        (LinearEquiv.symm_apply_eq _).2 (tensorEquiv_tmul_algebraMap m r).symm,
        _root_.TensorProduct.comm_tmul, IsBaseChange.equiv_tmul, IsScalarTower.algebraMap_smul]
    | add x y hx hy => simp [hx, hy]
  rw [funext hcomp]
  exact hℓ.equiv.bijective.comp ((_root_.TensorProduct.comm S M S').bijective.comp
    ((h.out.tensorEquiv M).symm.bijective.comp (_root_.TensorProduct.comm R R' M).bijective))

/-- If `N` is the base change of `M` from `S` to `S'` along `ℓ`, and the `R`-linear map `g` agrees
with `ℓ` pointwise, the comparison `R' ⊗_R M ⟶ N` induced by `g` is bijective. -/
theorem bijective_liftBaseChange_of_eq (g : M →ₗ[R] N) (ℓ : M →ₗ[S] N)
    (hgl : ∀ x, g x = ℓ x) (hℓ : IsBaseChange S' ℓ) :
    Function.Bijective (LinearMap.liftBaseChange R' g) := by
  obtain rfl : g = ℓ.restrictScalars R := LinearMap.ext hgl
  exact bijective_liftBaseChange ℓ hℓ

end Algebra.IsPushout
