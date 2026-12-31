/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/EqualizerBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.Basic

/-!
# Linear maps out of an extension of scalars

Three lemmas on the map `A' ⊗_A N → M` that an `A`-linear map `N → M` to an `A'`-module induces.

## Main results

* `bijective_liftBaseChange_restrictScalars_of_isPushout`: if `B = S ⊗_R A` and `B ⊗_A M → M'` is
  bijective, then `S ⊗_R M → M'` is bijective.
* `comp_eq_liftBaseChange_of_tmul`: a composite `A' ⊗_A N → M → M'` is the map induced by
  `N → M'` if it is so on the elements `1 ⊗ n`.
* `bijective_of_comp_liftBaseChange`: if in such a composite the first map and the composite are
  bijective, then so is the second.
-/

@[expose] public section

open TensorProduct

namespace LinearMap

variable {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A'] [Module.Flat A A']
  {N P Q : Type*} [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
  [AddCommGroup Q] [Module A Q]
  {M' P' Q' : Type*} [AddCommGroup M'] [Module A' M'] [Module A M'] [IsScalarTower A A' M']
  [AddCommGroup P'] [Module A' P'] [AddCommGroup Q'] [Module A' Q']

/-- Two `A'`-linear maps out of `A' ⊗[A] N` agreeing on the elements `1 ⊗ₜ n` are equal. -/
private theorem ext_of_one_tmul {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A']
    {N M : Type*} [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A' M]
    {f g : A' ⊗[A] N →ₗ[A'] M} (h : ∀ n, f (1 ⊗ₜ n) = g (1 ⊗ₜ n)) : f = g :=
  LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul r n => rw [← mul_one r, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul, h]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- If `B = S ⊗_R A` and `M' = B ⊗_A M` through an `A`-linear map `u : M → M'`, then `M' = S ⊗_R M`
through the same map. -/
theorem bijective_liftBaseChange_restrictScalars_of_isPushout {R S A B : Type*} [CommRing R]
    [CommRing S] [CommRing A] [CommRing B] [Algebra R S] [Algebra R A] [Algebra A B] [Algebra S B]
    [Algebra R B] [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
    {M M' : Type*} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [AddCommGroup M'] [Module B M'] [Module A M'] [IsScalarTower A B M'] [Module S M']
    [IsScalarTower S B M'] [Module R M'] [IsScalarTower R A M'] [IsScalarTower R S M']
    (u : M →ₗ[A] M') (hu : Function.Bijective (u.liftBaseChange B)) :
    Function.Bijective ((u.restrictScalars R).liftBaseChange S) := by
  have key : ((u.restrictScalars R).liftBaseChange S) =
      ((u.liftBaseChange B).restrictScalars S) ∘ₗ
        (Algebra.IsPushout.cancelBaseChange R S A B M).symm.toLinearMap := by
    ext m
    simp
  rw [key, LinearMap.coe_comp]
  exact hu.comp (Algebra.IsPushout.cancelBaseChange R S A B M).symm.bijective

/-- An equality of a composite with an extension of scalars, checked on pure tensors. -/
theorem comp_eq_liftBaseChange_of_tmul {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A']
    {N M M' : Type*} [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A' M]
    [AddCommGroup M'] [Module A' M'] [Module A M'] [IsScalarTower A A' M']
    (c : A' ⊗[A] N →ₗ[A'] M) (β : M →ₗ[A'] M') (μ : N →ₗ[A] M')
    (h : ∀ n, β (c (1 ⊗ₜ n)) = μ n) (z : A' ⊗[A] N) :
    β (c z) = μ.liftBaseChange A' z :=
  LinearMap.congr_fun (ext_of_one_tmul (f := β ∘ₗ c) (g := μ.liftBaseChange A') fun n ↦ by
    simpa using h n) z

/-- A linear map which, after a bijective extension of scalars, becomes a bijective extension of
scalars, is bijective. -/
theorem bijective_of_comp_liftBaseChange {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A']
    {N M M' : Type*} [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A' M]
    [AddCommGroup M'] [Module A' M'] [Module A M'] [IsScalarTower A A' M']
    (c : A' ⊗[A] N →ₗ[A'] M) (β : M →ₗ[A'] M') (μ : N →ₗ[A] M')
    (h : ∀ n, β (c (1 ⊗ₜ n)) = μ n) (hc : Function.Bijective c)
    (hμ : Function.Bijective (μ.liftBaseChange A')) : Function.Bijective β := by
  have hfun : β ∘ c = μ.liftBaseChange A' := funext (comp_eq_liftBaseChange_of_tmul c β μ h)
  rw [← hfun] at hμ
  exact (Function.Bijective.of_comp_iff β hc).1 hμ

end LinearMap
