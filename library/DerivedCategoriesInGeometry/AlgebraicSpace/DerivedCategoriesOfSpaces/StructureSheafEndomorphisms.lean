/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GlobalFunctionsColimit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineSpaceGammaFullyFaithful
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Linear
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Defs
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Preliminaries.DerivedCategories.Triangulated.HomDualizing
public import Preliminaries.ModulesOnSites.UnitEndomorphisms

/-!
# The endomorphisms of the structure sheaf of the spectrum of a ring

Let `k` be a commutative ring and `X` an algebraic space isomorphic to $\operatorname{Spec}(k)$.
The endomorphisms of $\mathcal{O}_X$ in $D(X)$ are the scalars.

## Main results

* `AlgebraicGeometry.Space.bijective_scalarsOver`: $k \to \Gamma(X, \mathcal{O}_X)$ is bijective.
* `AlgebraicGeometry.Space.bijective_toSpanSingleton_id_structureObj`: so is
  $k \to \operatorname{End}_{D(X)}(\mathcal{O}_X)$.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (k : Type u) [CommRing k] {P : BigFppfOver B S hS}
  (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k)) {X : AlgebraicSpaces B S hS}

/-- The functions on a representable algebraic space are those of the scheme: pullback of functions
along an isomorphism `X ≅ P` to an object of the site is bijective. -/
theorem bijective_pullbackToGlobalFunctions_of_isIso (h : X ⟶ schemeSpace P) [IsIso h] :
    Function.Bijective (pullbackToGlobalFunctions B S hS X P h) := by
  rw [pullbackToGlobalFunctions_eq B S hS X P h]
  exact (bijective_globalFunctionsMap_of_isIso B S hS (asIso h)).comp
    (reprGlobalFunctionsEquiv B S hS P).symm.bijective

/-- For `X ≅ Spec k` the ring homomorphism `k →+* Γ(X, 𝒪_X)` is bijective. -/
theorem bijective_scalarsOver [IsIso p] (h : X ⟶ schemeSpace P) [IsIso h] :
    Function.Bijective (scalarsOver k p h) :=
  have : IsIso p.appTop := inferInstanceAs (IsIso (Scheme.Γ.map p.op))
  (bijective_pullbackToGlobalFunctions_of_isIso h).comp
    (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop))

/-- **The endomorphisms of `𝒪_X` in `D(X)` are the scalars**, for `X ≅ Spec k`. -/
theorem bijective_toSpanSingleton_id_structureObj [IsIso p] (h : X ⟶ schemeSpace P) [IsIso h] :
    letI := modulesLinearOver k p h
    Function.Bijective (LinearMap.toSpanSingleton k
      (DCAG.IntegralTransform.structureObj X ⟶ DCAG.IntegralTransform.structureObj
        X)
      (𝟙 (DCAG.IntegralTransform.structureObj X))) := by
  let _ := modulesLinearOver k p h
  exact Functor.bijective_toSpanSingleton_id_obj (DerivedCategory.singleFunctor
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) 0)
    (DCAG.SheafOfModules.bijective_toSpanSingleton_id_unit _ _ (bijective_scalarsOver k p h))

end AlgebraicGeometry.Space
