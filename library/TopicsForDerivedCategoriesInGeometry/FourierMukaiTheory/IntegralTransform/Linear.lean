/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Linear
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Basic

/-!
# Integral transforms of algebraic spaces over a ring are linear

Let `P` be a scheme over `Spec k`, for a commutative ring `k`. The integral transform
`Φ_K = Rq_*(Lp^*(-) ⊗^𝐋 K)` of a kernel on a span of algebraic spaces over `P` is `k`-linear, for
the linear structures `AlgebraicGeometry.Space.modulesLinearOver`.

## Main results

* `DCAG.IntegralTransform.linear_spanTransform`: the transform along a span `Y₁ ← W ⟶ Y₂`.
* `DCAG.IntegralTransform.linear_transformOver`: the relative transform with kernel on
  `Y₁ ×_Z Y₂`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (k : Type u) [CommRing k] {P : BigFppfOver B S hS}
  (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k))

/-- **The integral transform `Rq₂_*(Lq₁^*(-) ⊗^𝐋 K)` along a span `Y₁ ← W ⟶ Y₂` over a scheme over
`Spec k` is `k`-linear.** -/
theorem linear_spanTransform {Y₁ Y₂ W : AlgebraicSpaces B S hS} (q₁ : W ⟶ Y₁) (q₂ : W ⟶ Y₂)
    (h₁ : Y₁ ⟶ schemeSpace P) (h₂ : Y₂ ⟶ schemeSpace P) (hq : q₁ ≫ h₁ = q₂ ≫ h₂)
    (K : D B S hS W) :
    letI := modulesLinearOver k p h₁; letI := modulesLinearOver k p h₂
    (spanTransform q₁ q₂ K).Linear k := by
  let _ := modulesLinearOver k p h₁
  let _ := modulesLinearOver k p h₂
  let _ := modulesLinearOver k p (q₁ ≫ h₁)
  have := linear_pull k p q₁ h₁ rfl
  have := linear_tensor_flip_obj k p (q₁ ≫ h₁) K
  have := linear_push k p q₂ h₂ hq.symm
  exact Functor.linear_of_iso k (spanTransformIsoComp q₁ q₂ K).symm

/-- **The relative integral transform with kernel on `Y₁ ×_Z Y₂` is `k`-linear**, for a base `Z`
with a morphism to a scheme over `Spec k`. -/
theorem linear_transformOver {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z)
    (h : Z ⟶ schemeSpace P) (K : D B S hS (pullback g₁ g₂)) :
    letI := modulesLinearOver k p (g₁ ≫ h); letI := modulesLinearOver k p (g₂ ≫ h)
    (transformOver g₁ g₂ K).Linear k :=
  linear_spanTransform k p _ _ (g₁ ≫ h) (g₂ ≫ h) (pullback.condition_assoc h) K

end DCAG.IntegralTransform
