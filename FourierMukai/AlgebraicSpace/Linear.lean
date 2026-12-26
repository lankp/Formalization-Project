/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Functors
public import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.ModulesLinearOver
public import FourierMukai.ForStacks.CategoryTheory.Sites.Cohomology.DerivedTensor.Linear
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposModulesHomEq
public import StacksFrontier.CategoryTheory.Functor.Derived.Linear
public import StacksFrontier.RingTheory.LocalCohomology.ArtinianOverLocalRing

/-!
# The derived functors of algebraic spaces over a ring are linear

Let `P` be a scheme over `Spec k`, for a commutative ring `k`. For an algebraic space `X` over `P`
the ring `k` acts on the `𝒪_X`-modules (`AlgebraicGeometry.Space.modulesLinearOver`), hence on
`D(X)`, by Mathlib's linear structure on the derived category of a linear category. The derived
pullback and pushforward along a morphism over `P`, and the derived tensor product with a fixed
object, are `k`-linear.

## Main results

* `FourierMukai.AlgebraicSpace.linear_pull`, `FourierMukai.AlgebraicSpace.linear_push`: `Lf^*` and
  `Rf_*` are `k`-linear.
* `FourierMukai.AlgebraicSpace.linear_tensor_flip_obj`: `- ⊗^𝐋 K` is `k`-linear.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (k : Type u) [CommRing k] {P : BigFppfOver B S hS}
  (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k)) {X Y : AlgebraicSpaces B S hS}

/-- **The derived pullback `Lf^*` is `k`-linear**, for a morphism `f : X ⟶ Y` over a scheme `P`
over `Spec k`. On modules this is AxiomMath's
`AlgebraicGeometry.Space.modulePullback_map_globalSmul_pullbackToGlobalFunctions`, and a left
derived functor of a `k`-linear functor is `k`-linear by AxiomMath's
`CategoryTheory.Functor.linear_of_isLeftDerivedFunctor`. -/
theorem linear_pull (f : X ⟶ Y) {g : X ⟶ schemeSpace P} (h : Y ⟶ schemeSpace P) (w : f ≫ h = g) :
    letI := modulesLinearOver k p h; letI := modulesLinearOver k p g
    (pull f).Linear k := by
  subst w
  let _ := modulesLinearOver k p h
  let _ := modulesLinearOver k p (f ≫ h)
  have h₀ :
      (smallEtaleRingedToposHom B S hS f).toRingedToposModulesHom.pullbackModules.Linear k :=
    Stacks.SheafOfModules.linear_of_map_globalSmul (scalarsOver k p h) (scalarsOver k p (f ≫ h))
      (modulePullback B S hS f)
      (fun _ M ↦ modulePullback_map_globalSmul_pullbackToGlobalFunctions f h M _)
  have : (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules.Linear k :=
    Functor.linear_of_iso k
      (eqToIso (smallEtaleRingedToposHom B S hS f).pullbackModules_toRingedToposModulesHom)
  exact Functor.linear_of_isLeftDerivedFunctor k (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
    (pull f) ((smallEtaleModulePullbackOnHomotopy B S hS f).totalLeftDerivedCounit
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))

/-- **The derived pushforward `Rf_*` is `k`-linear**, for a morphism `f : X ⟶ Y` over a scheme `P`
over `Spec k`: it is right adjoint to `Lf^*` (AxiomMath's
`Stacks.LocalCohomology.rightAdjoint_linear`). -/
theorem linear_push (f : X ⟶ Y) {g : X ⟶ schemeSpace P} (h : Y ⟶ schemeSpace P) (w : f ≫ h = g) :
    letI := modulesLinearOver k p h; letI := modulesLinearOver k p g
    (push f).Linear k :=
  letI := modulesLinearOver k p h
  letI := modulesLinearOver k p g
  have := linear_pull k p f h w
  Stacks.LocalCohomology.rightAdjoint_linear (pullPushAdj f)

/-- **The derived tensor product `- ⊗^𝐋 K` on `D(X)` is `k`-linear**, for an algebraic space `X`
over a scheme `P` over `Spec k`. -/
theorem linear_tensor_flip_obj (h : X ⟶ schemeSpace P) (K : D B S hS X) :
    letI := modulesLinearOver k p h
    ((tensor X).flip.obj K).Linear k :=
  Stacks.SheafOfModules.DerivedTensorProduct.linear_tensor_flip_obj _ (scalarsOver k p h)
    (smallEtaleDerivedTensorProduct B S hS X) K

end FourierMukai.AlgebraicSpace
