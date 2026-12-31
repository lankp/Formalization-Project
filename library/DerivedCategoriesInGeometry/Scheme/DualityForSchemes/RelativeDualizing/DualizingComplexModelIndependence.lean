/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DualizingComplexModelIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonExactFunctor
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelEquivalence

/-!
# Dualizing complexes do not depend on the model of the derived category

The equivalence of two models of the derived category of `𝒪_X`-modules preserves and reflects
dualizing complexes.

## Main results

* `DCAG.Duality.isDualizingComplex_modelEquiv_iff`: the statement for all objects.
* `DCAG.Duality.isDualizingComplex_singleFunctor_model_iff`: the statement for a module in one
  degree.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DCAG.DerivedModel
open DCAG.Perfect (derivedEquivalence)

universe u w z

namespace DCAG.Duality

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- An object is given by a dualizing complex on the affine open `U` if and only if its image in
another model of the derived category is. -/
theorem hasDualizingModelOn_modelEquiv_iff (h₁ : HasDerivedCategory.{w} X.Modules)
    (h₂ : HasDerivedCategory.{z} X.Modules) (K : @DerivedCategory X.Modules _ _ h₁)
    (U : X.Opens) (hU : IsAffineOpen U) :
    @HasDualizingModelOn X _ h₂ ((derivedEquivalence h₁ h₂).functor.obj K) U hU ↔
      @HasDualizingModelOn X _ h₁ K U hU := by
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let hU' := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  let e := (modelEquivCompMapDerivedCategoryIso (Scheme.Modules.restrictFunctor U.ι)
    h₁ h₂ hU').app K
  constructor
  · rintro ⟨ω, hω, ⟨i⟩⟩
    exact ⟨ω, hω, ⟨e.symm ≪≫ i⟩⟩
  · rintro ⟨ω, hω, ⟨i⟩⟩
    exact ⟨ω, hω, ⟨e ≪≫ i⟩⟩

/-- An object is a dualizing complex if and only if its image in another model of the derived
category is. -/
theorem isDualizingComplex_modelEquiv_iff (h₁ : HasDerivedCategory.{w} X.Modules)
    (h₂ : HasDerivedCategory.{z} X.Modules) (K : @DerivedCategory X.Modules _ _ h₁) :
    @IsDualizingComplex X _ h₂ ((derivedEquivalence h₁ h₂).functor.obj K) ↔
      @IsDualizingComplex X _ h₁ K :=
  forall_congr' fun U ↦ forall_congr' fun hU ↦ hasDualizingModelOn_modelEquiv_iff h₁ h₂ K U hU

/-- A module in degree `n` is a dualizing complex at one model of the derived category if and only
if it is at another. -/
theorem isDualizingComplex_singleFunctor_model_iff (h₁ : HasDerivedCategory.{w} X.Modules)
    (h₂ : HasDerivedCategory.{z} X.Modules) (n : ℤ) (M : X.Modules) :
    @IsDualizingComplex X _ h₂ ((@DerivedCategory.singleFunctor X.Modules _ _ h₂ n).obj M) ↔
      @IsDualizingComplex X _ h₁ ((@DerivedCategory.singleFunctor X.Modules _ _ h₁ n).obj M) := by
  have e : (derivedEquivalence h₁ h₂).functor.obj
      ((@DerivedCategory.singleFunctor X.Modules _ _ h₁ n).obj M) ≅
        (@DerivedCategory.singleFunctor X.Modules _ _ h₂ n).obj M :=
    (Functor.associator (CochainComplex.singleFunctor X.Modules n)
      (@DerivedCategory.Q X.Modules _ _ h₁) (derivedEquivalence h₁ h₂).functor).app M ≪≫
    (Functor.isoWhiskerLeft (CochainComplex.singleFunctor X.Modules n)
      (modelCompQIso h₁ h₂)).app M
  rw [← isDualizingComplex_modelEquiv_iff h₁ h₂]
  exact ⟨fun h ↦ @isDualizingComplex_of_iso X _ h₂ _ _ e.symm h,
    fun h ↦ @isDualizingComplex_of_iso X _ h₂ _ _ e h⟩

end DCAG.Duality
