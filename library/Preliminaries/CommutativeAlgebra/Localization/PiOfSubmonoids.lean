/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/PiOfSubmonoids.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Finite products of localizations at different submonoids

## Main results

* `isBaseChange_pi_of_forall_isBaseChange`: a finite product of base changes of `M` to `A`-algebras
  `B i` is the base change to `∏ B i`.
* `isLocalizedModule_pi_of_isLocalization_pi`: if `N i` is a localization of `M` at `Sb i`, and the
  product of the localizations `B i` of `A` at `Sb i` is a localization of `A` at `S`, then `∏ N i`
  is a localization of `M` at `S`.
-/

@[expose] public section

open TensorProduct

universe u v w

variable {A : Type u} [CommRing A] {ι : Type v}
  {B : ι → Type w} [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
  {M : Type*} [AddCommGroup M] [Module A M]
  {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)]
  [∀ i, Module (B i) (N i)] [∀ i, IsScalarTower A (B i) (N i)]

/-- A finite product of base changes of `M` to `A`-algebras `B i` is the base change to `∏ B i`. -/
theorem isBaseChange_pi_of_forall_isBaseChange [Finite ι] (f : ∀ i, M →ₗ[A] N i)
    (hf : ∀ i, IsBaseChange (B i) (f i)) :
    IsBaseChange (∀ i, B i) (LinearMap.pi f) := by
  classical
  cases nonempty_fintype ι
  refine IsTensorProduct.of_equiv (f := _)
    ((TensorProduct.comm A (∀ i, B i) M) ≪≫ₗ
      (TensorProduct.piRight A A M (fun i ↦ B i)) ≪≫ₗ
        LinearEquiv.piCongrRight
          (fun i ↦ (TensorProduct.comm A M (B i)) ≪≫ₗ ((hf i).equiv.restrictScalars A))) ?_
  intro b m
  funext i
  simp

/-- Let `N i` and `B i` be localizations of `M` and `A` at `Sb i`, for `i` in a finite set. If
`∏ B i` is a localization of `A` at `S`, then `∏ N i` is a localization of `M` at `S`. -/
theorem isLocalizedModule_pi_of_isLocalization_pi [Finite ι] (S : Submonoid A)
    (Sb : ι → Submonoid A) [∀ i, IsLocalization (Sb i) (B i)]
    (hS : IsLocalization S (∀ i, B i))
    (f : ∀ i, M →ₗ[A] N i) [∀ i, IsLocalizedModule (Sb i) (f i)] :
    IsLocalizedModule S (LinearMap.pi f) := by
  have := hS
  rw [isLocalizedModule_iff_isBaseChange S (∀ i, B i)]
  exact isBaseChange_pi_of_forall_isBaseChange f
    fun i ↦ (isLocalizedModule_iff_isBaseChange (Sb i) (B i) (f i)).mp inferInstance
