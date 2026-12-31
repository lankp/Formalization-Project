/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Monoidal/ModelComparisonMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import Preliminaries.DerivedCategories.DerivedTildeEquivalence.DerivedAdjunction
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionComparison
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparison
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatMonoidalFunctor
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.MapDerivedCategoryMonoidal
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction

/-!
# The comparison of two models of a derived category is monoidal

Let `A` be an abelian monoidal category in which every complex has a K-flat resolution, and let
`D(A)` and `D(A)'` be two localizations of the category of complexes at the quasi-isomorphisms. The
equivalence of `D(A)` and `D(A)'` is monoidal for the derived tensor products.

## Main definitions

* `CategoryTheory.modelEquivKFlatQIso`: on K-flat complexes the equivalence commutes with the
  localization functors.
* `CategoryTheory.modelEquivFunctorMonoidal`: the equivalence is monoidal.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CochainComplex.KFlatMonoidal CochainComplex.KFlatBifunctor DCAG.DerivedModel

universe w w' v₁ u₁

namespace CategoryTheory

attribute [local instance] homotopyMonoidal homotopyBraided

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [MonoidalCategory A]
  [(curriedTensor A).Additive] [∀ X : A, ((curriedTensor A).obj X).Additive]
  [∀ (X₁ X₂ : GradedObject ℤ A), GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X₁)]
  [∀ X₂ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

omit [∀ X₁ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X₁)]
  [∀ X₂ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- The identity functor maps K-flat complexes to K-flat complexes. -/
theorem kFlat_mapHomologicalComplex_id (K : CochainComplex A ℤ)
    (hK : KFlat (curriedTensor A) K) :
    KFlat (curriedTensor A) (((𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  hK

/-- On K-flat complexes the equivalence of two models of `D(A)` commutes with the localization
functors. -/
def modelEquivKFlatQIso (h₁ : HasDerivedCategory.{w} A) (h₂ : HasDerivedCategory.{w'} A) :
    @kFlatQ A A A _ _ _ _ _ _ (curriedTensor A) _ _ _ h₁ ⋙
        (DCAG.Perfect.derivedEquivalence h₁ h₂).functor ≅
      CochainComplex.KFlatMonoidal.kFlatLift (𝟭 A) kFlat_mapHomologicalComplex_id ⋙
        @kFlatQ A A A _ _ _ _ _ _ (curriedTensor A) _ _ _ h₂ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Localization.compUniqFunctor (@DerivedCategory.Qh A _ _ h₁)
      (@DerivedCategory.Qh A _ _ h₂) (HomotopyCategory.subcategoryAcyclic A).trW) ≪≫
    Functor.isoWhiskerRight ((kFlatObjects (curriedTensor A)).ι.rightUnitor.symm ≪≫
      Functor.isoWhiskerLeft _ (Functor.mapHomotopyCategoryIdIso A _).symm ≪≫
      (ObjectProperty.liftCompιIso _ _ _).symm) _ ≪≫
    Functor.associator _ _ _

/-- The equivalence of two models of `D(A)` is monoidal for the derived tensor products. -/
@[instance_reducible]
def modelEquivFunctorMonoidal [BraidedCategory (CochainComplex A ℤ)]
    (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
      KFlat (curriedTensor A) P ∧ QuasiIso f)
    (h₁ : HasDerivedCategory.{w} A) (h₂ : HasDerivedCategory.{w'} A) :
    @Functor.Monoidal _ _ (@derivedMonoidal A _ _ _ _ _ _ _ _ _ _ _ h₁ _ hres) _ _
      (@derivedMonoidal A _ _ _ _ _ _ _ _ _ _ _ h₂ _ hres)
          (DCAG.Perfect.derivedEquivalence h₁ h₂).functor :=
  @CochainComplex.KFlatMonoidal.derivedFunctorMonoidal A _ _ _ _ _ _ _ _ _ _ _ A _ _ _ _ _ _ _ _ _
    _ _ (𝟭 A) _ _ _
    kFlat_mapHomologicalComplex_id _ _ h₁ h₂ hres hres _ (modelEquivKFlatQIso h₁ h₂)

end CategoryTheory

end
