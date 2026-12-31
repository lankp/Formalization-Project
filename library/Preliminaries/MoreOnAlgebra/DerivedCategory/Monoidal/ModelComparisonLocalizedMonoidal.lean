/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Monoidal/ModelComparisonLocalizedMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictUnit
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.DerivedCategories.DerivedCategory.Monoidal.ModelComparisonMonoidal
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction

/-!
# The monoidal structures of two models of the derived category

Let two models of the derived category of `A` be given, and a functor `Φ` between them that commutes
with the localization functors. Then `Φ` is monoidal for the structures `derivedMonoidal`.

## Main definitions

* `CochainComplex.KFlatMonoidal.modelComparisonMonoidal`: the monoidal structure on `Φ`.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CochainComplex.KFlatBifunctor

universe w₁ w₂ v u

namespace CochainComplex.KFlatMonoidal

attribute [local instance] homotopyMonoidal

variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  [(curriedTensor A).Additive] [∀ X : A, ((curriedTensor A).obj X).Additive]
  [∀ X₁ X₂ : GradedObject ℤ A, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X₁)]
  [∀ X₂ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory (CochainComplex A ℤ)]
  (h₁ : HasDerivedCategory.{w₁} A) (h₂ : HasDerivedCategory.{w₂} A)
  (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
    _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) P ∧ QuasiIso f)
  (Φ : @DerivedCategory A _ _ h₁ ⥤ @DerivedCategory A _ _ h₂)
  (e : @DerivedCategory.Qh A _ _ h₁ ⋙ Φ ≅ @DerivedCategory.Qh A _ _ h₂)

/-- The functor `Φ` between the synonyms of the two models. It is an abbreviation, since it is `Φ`.
-/
abbrev modelComparisonLocalized :
    @DerivedLocalized A _ _ _ _ _ _ _ _ _ _ _ h₁ _ hres ⥤
      @DerivedLocalized A _ _ _ _ _ _ _ _ _ _ _ h₂ _ hres := Φ

/-- The functor `Φ` extends the localization functor of the second model. -/
@[instance_reducible]
def modelComparisonLifting :
    letI := @kFlatQ_isLocalization A A A _ _ _ _ _ _ (curriedTensor A) _ _ _ h₁ hres
    letI := @kFlatQ_isLocalization A A A _ _ _ _ _ _ (curriedTensor A) _ _ _ h₂ hres
    Localization.Lifting
      (Localization.Monoidal.toMonoidalCategory
        (@kFlatQ A A A _ _ _ _ _ _ (curriedTensor A) _ _ _ h₁)
        (kFlatQuasiIso (curriedTensor A))
        (Iso.refl ((@kFlatQ A A A _ _ _ _ _ _ (curriedTensor A) _ _ _ h₁).obj (𝟙_ _))))
      (kFlatQuasiIso (curriedTensor A))
      (Localization.Monoidal.toMonoidalCategory
        (@kFlatQ A A A _ _ _ _ _ _ (curriedTensor A) _ _ _ h₂)
        (kFlatQuasiIso (curriedTensor A))
        (Iso.refl ((@kFlatQ A A A _ _ _ _ _ _ (curriedTensor A) _ _ _ h₂).obj (𝟙_ _))))
      (modelComparisonLocalized h₁ h₂ hres Φ) :=
  ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e⟩

/-- A functor between two models of the derived category that commutes with the localization
functors is monoidal. -/
@[instance_reducible]
def modelComparisonMonoidal :
    letI := @derivedMonoidal A _ _ _ _ _ _ _ _ _ _ _ h₁ _ hres
    letI := @derivedMonoidal A _ _ _ _ _ _ _ _ _ _ _ h₂ _ hres
    Φ.Monoidal :=
  letI := @kFlatQ_isLocalization A A A _ _ _ _ _ _ (curriedTensor A) _ _ _ h₁ hres
  letI := @kFlatQ_isLocalization A A A _ _ _ _ _ _ (curriedTensor A) _ _ _ h₂ hres
  letI := modelComparisonLifting h₁ h₂ hres Φ e
  (Localization.Monoidal.functorMonoidalOfComp
    (Localization.Monoidal.toMonoidalCategory
      (@kFlatQ A A A _ _ _ _ _ _ (curriedTensor A) _ _ _ h₁)
      (kFlatQuasiIso (curriedTensor A))
      (Iso.refl ((@kFlatQ A A A _ _ _ _ _ _ (curriedTensor A) _ _ _ h₁).obj (𝟙_ _))))
    (kFlatQuasiIso (curriedTensor A))
    (modelComparisonLocalized h₁ h₂ hres Φ)
    (Localization.Monoidal.toMonoidalCategory
      (@kFlatQ A A A _ _ _ _ _ _ (curriedTensor A) _ _ _ h₂)
      (kFlatQuasiIso (curriedTensor A))
      (Iso.refl ((@kFlatQ A A A _ _ _ _ _ _ (curriedTensor A) _ _ _ h₂).obj (𝟙_ _)))) :
    (modelComparisonLocalized h₁ h₂ hres Φ).Monoidal)

end CochainComplex.KFlatMonoidal
