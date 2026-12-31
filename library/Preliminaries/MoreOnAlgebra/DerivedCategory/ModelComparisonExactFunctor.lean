/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/ModelComparisonExactFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparison

/-!
# Exact functors and the comparison of derived categories

The functors between derived categories given by an exact functor commute with the equivalences
`DCAG.Perfect.derivedEquivalence` between derived categories for two choices of the localization.

## Main definitions

* `DCAG.DerivedModel.modelEquivCompMapDerivedCategoryIso`: the change of the localization at the
  source.
* `DCAG.DerivedModel.mapDerivedCategoryCompModelEquivIso`: the change of the localization at the
  target.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open DCAG.Perfect (derivedEquivalence)

universe u v u' v' w z w'

namespace DCAG.DerivedModel

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The functor between derived categories given by an exact functor commutes with a change of the
derived category of the source. -/
def modelEquivCompMapDerivedCategoryIso (h₁ : HasDerivedCategory.{w} C)
    (h₂ : HasDerivedCategory.{z} C) (hD : HasDerivedCategory.{w'} D) :
    (derivedEquivalence h₁ h₂).functor ⋙ @Functor.mapDerivedCategory C _ _ h₂ D _ _ hD F _ _ _ ≅
      @Functor.mapDerivedCategory C _ _ h₁ D _ _ hD F _ _ _ :=
  letI := h₁
  letI _l₁ : Localization.Lifting (@DerivedCategory.Q C _ _ h₁)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ @DerivedCategory.Q D _ _ hD)
      ((derivedEquivalence h₁ h₂).functor ⋙
        @Functor.mapDerivedCategory C _ _ h₂ D _ _ hD F _ _ _) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (modelCompQIso h₁ h₂) _ ≪≫
      @Functor.mapDerivedCategoryFactors C _ _ h₂ D _ _ hD F _ _ _⟩
  letI _l₂ : Localization.Lifting (@DerivedCategory.Q C _ _ h₁)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ @DerivedCategory.Q D _ _ hD)
      (@Functor.mapDerivedCategory C _ _ h₁ D _ _ hD F _ _ _) :=
    ⟨@Functor.mapDerivedCategoryFactors C _ _ h₁ D _ _ hD F _ _ _⟩
  Localization.liftNatIso (@DerivedCategory.Q C _ _ h₁)
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ @DerivedCategory.Q D _ _ hD)
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ @DerivedCategory.Q D _ _ hD)
    _ _ (Iso.refl _)

/-- The functor between derived categories given by an exact functor commutes with a change of the
derived category of the target. -/
def mapDerivedCategoryCompModelEquivIso (h : HasDerivedCategory.{w} C)
    (hD₁ : HasDerivedCategory.{z} D) (hD₂ : HasDerivedCategory.{w'} D) :
    @Functor.mapDerivedCategory C _ _ h D _ _ hD₁ F _ _ _ ⋙ (derivedEquivalence hD₁ hD₂).functor ≅
      @Functor.mapDerivedCategory C _ _ h D _ _ hD₂ F _ _ _ :=
  letI := h
  letI _l₁ : Localization.Lifting (@DerivedCategory.Q C _ _ h)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ @DerivedCategory.Q D _ _ hD₂)
      (@Functor.mapDerivedCategory C _ _ h D _ _ hD₁ F _ _ _ ⋙
        (derivedEquivalence hD₁ hD₂).functor) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (@Functor.mapDerivedCategoryFactors C _ _ h D _ _ hD₁ F _ _ _) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (modelCompQIso hD₁ hD₂)⟩
  letI _l₂ : Localization.Lifting (@DerivedCategory.Q C _ _ h)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ @DerivedCategory.Q D _ _ hD₂)
      (@Functor.mapDerivedCategory C _ _ h D _ _ hD₂ F _ _ _) :=
    ⟨@Functor.mapDerivedCategoryFactors C _ _ h D _ _ hD₂ F _ _ _⟩
  Localization.liftNatIso (@DerivedCategory.Q C _ _ h)
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ @DerivedCategory.Q D _ _ hD₂)
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ @DerivedCategory.Q D _ _ hD₂)
    _ _ (Iso.refl _)

end DCAG.DerivedModel
