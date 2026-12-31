/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/FiniteFreeTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Adic completion and tensor products with finite free modules

## Main definitions

* `adicCompletionTensorMap`: the map `AdicCompletion I M ⊗[A] N → AdicCompletion I (M ⊗[A] N)`, an
  isomorphism if `N` is finite and free.
-/

noncomputable section

universe u v v' w w'

/-- The natural comparison from tensoring an adic completion to completing a tensor product. -/
public def adicCompletionTensorMap
    {A : Type u} [CommRing A] (I : Ideal A)
    (M : Type v) [AddCommGroup M] [Module A M]
    (N : Type w) [AddCommGroup N] [Module A N] :
    TensorProduct A (AdicCompletion I M) N →ₗ[A]
      AdicCompletion I (TensorProduct A M N) :=
  TensorProduct.lift
    (((LinearMap.restrictScalarsₗ A (AdicCompletion I A) _ _ A).comp
      ((AdicCompletion.map I).comp (TensorProduct.mk A M N).flip)).flip)

/-- `adicCompletionTensorMap` sends `x ⊗ₜ n` to the image of `x` under the map on adic
completions induced by `m ↦ m ⊗ₜ n`. -/
@[simp]
public theorem adicCompletionTensorMap_tmul
    {A : Type u} [CommRing A] (I : Ideal A)
    (M : Type v) [AddCommGroup M] [Module A M]
    (N : Type w) [AddCommGroup N] [Module A N]
    (x : AdicCompletion I M) (n : N) :
    adicCompletionTensorMap I M N (TensorProduct.tmul A x n) =
      AdicCompletion.map I ((TensorProduct.mk A M N).flip n) x := by
  simp [adicCompletionTensorMap]
