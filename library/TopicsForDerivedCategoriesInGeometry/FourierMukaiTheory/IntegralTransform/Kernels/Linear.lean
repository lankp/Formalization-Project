/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Linear

/-!
# Linearity of integral transforms in the kernel

Let `k` be a commutative ring and `Y₁ ← W ⟶ Y₂` a span of algebraic spaces over a scheme over
`Spec k`. The transformation `Φ_w : Φ_M ⟶ Φ_N` induced by a morphism of kernels `w : M ⟶ N` in
`D(𝒪_W)` depends `k`-linearly on `w`.

## Main results

* `DCAG.IntegralTransform.linear_tensor_obj`: the derived tensor product `K ⊗^𝐋 -` is
  `k`-linear.
* `DCAG.IntegralTransform.spanTransformMap_add_app`,
  `DCAG.IntegralTransform.spanTransformMap_smul_app`: the components of `Φ_w` are additive
  and `k`-linear in `w`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (k : Type u) [CommRing k] {P : BigFppfOver B S hS}
  (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k)) {X Y₁ Y₂ W : AlgebraicSpaces B S hS}

/-- **The derived tensor product `K ⊗^𝐋 -` on `D(X)` is `k`-linear**, for an algebraic space `X`
over a scheme `P` over `Spec k`. -/
theorem linear_tensor_obj (h : X ⟶ schemeSpace P) (K : D B S hS X) :
    letI := modulesLinearOver k p h
    ((tensor X).obj K).Linear k := by
  let _ := modulesLinearOver k p h
  have := linear_tensor_flip_obj k p h K
  exact Functor.linear_of_iso k ((tensorBraiding X).app K).symm

instance additive_tensor_obj (K : D B S hS X) : ((tensor X).obj K).Additive :=
  Functor.additive_of_iso ((tensorBraiding X).app K).symm

variable (q₁ : W ⟶ Y₁) (q₂ : W ⟶ Y₂) {M N : D B S hS W}

/-- The components of `Φ_w` are additive in `w`. -/
@[simp]
theorem spanTransformMap_add_app (w w' : M ⟶ N) (A : D B S hS Y₁) :
    (spanTransformMap q₁ q₂ (w + w')).app A =
      (spanTransformMap q₁ q₂ w).app A + (spanTransformMap q₁ q₂ w').app A := by
  have : (push q₂).Additive := (pullPushAdj q₂).right_adjoint_additive
  simp only [spanTransformMap_app]
  exact (congrArg (push q₂).map (((tensor W).obj ((pull q₁).obj A)).map_add)).trans
    (push q₂).map_add

/-- The components of `Φ_w` are `k`-linear in `w`. -/
theorem spanTransformMap_smul_app (h : Y₂ ⟶ schemeSpace P) (a : k) (w : M ⟶ N)
    (A : D B S hS Y₁) :
    letI := modulesLinearOver k p h; letI := modulesLinearOver k p (q₂ ≫ h)
    (spanTransformMap q₁ q₂ (a • w)).app A = a • (spanTransformMap q₁ q₂ w).app A := by
  let _ := modulesLinearOver k p h
  let _ := modulesLinearOver k p (q₂ ≫ h)
  have := linear_push k p q₂ h rfl
  have := linear_tensor_obj k p (q₂ ≫ h) ((pull q₁).obj A)
  simp only [spanTransformMap_app]
  exact (congrArg (push q₂).map (((tensor W).obj ((pull q₁).obj A)).map_smul a w)).trans
    ((push q₂).map_smul a _)

end DCAG.IntegralTransform
