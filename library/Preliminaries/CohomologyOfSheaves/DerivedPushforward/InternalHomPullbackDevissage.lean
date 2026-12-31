/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/InternalHomPullbackDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Preliminaries.Categories.CommutingSquares
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaUnitKFlat
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.BaseChange
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianObjectsLocalizing
public import Preliminaries.CohomologyOnSites.Perfect.DualityPairing
public import Preliminaries.CohomologyOnSites.Sheaves.Cohomology.DerivedPushforward.InternalHomPullbackDinaturality
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.Injectives.DerivedCategory.LocallySmall
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import SchemeTheory.Divisors.AssociatedPoints

/-!
# The comparison of a functor with internal hom is natural in the first argument

Let `P` be a functor between categories with internal hom and tensor product that is compatible with
the tensor products. The comparison `P H(A, B) ⟶ H(P A, P B)` is natural in `A`. Hence it is an
isomorphism at a retract of an object at which it is one.

## Main definitions

* `DCAG.Cohomology.DerivedInternalHomPullback.Transpose.homComparisonNatTrans`: the comparison as a
  natural transformation.

## Main results

* `DCAG.Cohomology.DerivedInternalHomPullback.Transpose.homComparison_naturality_source`: the
  naturality.
* `DCAG.Cohomology.DerivedInternalHomPullback.Transpose.isIso_homComparison_of_retract`: the
  statement on retracts.

## References

* [Stacks Project, Tag 08I3](https://stacks.math.columbia.edu/tag/08I3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  TopologicalSpace Opposite
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedInternalHomPullback

universe u

namespace Transpose

/-! ### The source and the target as functors of the first argument -/

section Functors

variable {D₁ D₂ : Type*} [Category D₁] [Category D₂]
  (P : D₁ ⥤ D₂) (H₁ : D₁ᵒᵖ ⥤ D₁ ⥤ D₁) (H₂ : D₂ᵒᵖ ⥤ D₂ ⥤ D₂)

/-- The left-hand side of the comparison as a functor of its first argument, `E ↦ P SheafHom₁(E, F)`
on `D₁ᵒᵖ`. -/
def comparisonSourceFunctor (F : D₁) : D₁ᵒᵖ ⥤ D₂ := H₁.flip.obj F ⋙ P

/-- The right-hand side of the comparison as a functor of its first argument,
`E ↦ SheafHom₂(P E, P F)` on `D₁ᵒᵖ`. -/
def comparisonTargetFunctor (F : D₁) : D₁ᵒᵖ ⥤ D₂ := P.op ⋙ H₂.flip.obj (P.obj F)

/-- The value of `comparisonSourceFunctor P H₁ F` at `E` is `P SheafHom₁(E, F)`. -/
@[simp]
theorem comparisonSourceFunctor_obj (F : D₁) (E : D₁ᵒᵖ) :
    (comparisonSourceFunctor P H₁ F).obj E = P.obj ((H₁.obj E).obj F) :=
  rfl

/-- The value of `comparisonTargetFunctor P H₂ F` at `E` is `SheafHom₂(P E, P F)`. -/
@[simp]
theorem comparisonTargetFunctor_obj (F : D₁) (E : D₁ᵒᵖ) :
    (comparisonTargetFunctor P H₂ F).obj E = (H₂.obj (op (P.obj E.unop))).obj (P.obj F) :=
  rfl

end Functors

/-! ### Naturality in the first argument -/

section OneCategoryNaturality

variable {D : Type*} [Category D] (H : Dᵒᵖ ⥤ D ⥤ D) (T : D × D ⥤ D)
  (e : ∀ A B C : D, (A ⟶ (H.obj (op B)).obj C) ≃ (T.obj (A, B) ⟶ C))

/-- Let `φ : A ⟶ B`. The two morphisms `H(B, F) ⊗ A ⟶ F`, by `H(A, F) ⊗ A` and by `H(B, F) ⊗ B`, are
equal. -/
theorem evaluation_dinatural (hnat : TensorHomEquivNaturalLeft H T e)
    (hdin : TensorHomEquivDinatural H T e) {A B : D} (φ : A ⟶ B) (F : D) :
    T.map ((H.map φ.op).app F ×ₘ 𝟙 A) ≫ evaluation H T e A F =
      T.map (𝟙 ((H.obj (op B)).obj F) ×ₘ φ) ≫ evaluation H T e B F := by
  have h₁ := hnat ((H.obj (op B)).obj F) ((H.obj (op A)).obj F) A F ((H.map φ.op).app F) (𝟙 _)
  have h₂ := hdin ((H.obj (op B)).obj F) B A F φ (𝟙 _)
  rw [Category.comp_id] at h₁
  rw [Category.id_comp] at h₂
  exact h₁.symm.trans h₂

end OneCategoryNaturality

section TwoCategoryNaturality

variable {D₁ D₂ : Type*} [Category D₁] [Category D₂]
  (P : D₁ ⥤ D₂) (H₁ : D₁ᵒᵖ ⥤ D₁ ⥤ D₁) (H₂ : D₂ᵒᵖ ⥤ D₂ ⥤ D₂)
  (T₁ : D₁ × D₁ ⥤ D₁) (T₂ : D₂ × D₂ ⥤ D₂)
  (e₁ : ∀ A B C : D₁, (A ⟶ (H₁.obj (op B)).obj C) ≃ (T₁.obj (A, B) ⟶ C))
  (e₂ : ∀ A B C : D₂, (A ⟶ (H₂.obj (op B)).obj C) ≃ (T₂.obj (A, B) ⟶ C))
  (m : T₁ ⋙ P ≅ P.prod P ⋙ T₂)

/-- Let `φ : A ⟶ B`. The two morphisms `P H(B, F) ⊗ P A ⟶ P F`, by `P H(A, F) ⊗ P A` and by
`P H(B, F) ⊗ P B`, are equal. -/
theorem homComparisonDatum_dinatural
    (hnat₁ : TensorHomEquivNaturalLeft H₁ T₁ e₁) (hdin₁ : TensorHomEquivDinatural H₁ T₁ e₁)
    {A B : D₁} (φ : A ⟶ B) (F : D₁) :
    T₂.map (P.map ((H₁.map φ.op).app F) ×ₘ 𝟙 (P.obj A)) ≫
        homComparisonDatum P H₁ T₁ T₂ e₁ m A F =
      T₂.map (𝟙 (P.obj ((H₁.obj (op B)).obj F)) ×ₘ P.map φ) ≫
        homComparisonDatum P H₁ T₁ T₂ e₁ m B F := by
  have key : ∀ {X₁ X₂ Y₁ Y₂ : D₁} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      T₂.map (P.map f ×ₘ P.map g) ≫ m.inv.app (Y₁, Y₂) =
        m.inv.app (X₁, X₂) ≫ P.map (T₁.map (f ×ₘ g)) := fun f g ↦ by
    simpa using m.inv.naturality (X := (_, _)) (Y := (_, _)) (f ×ₘ g)
  have hA := key ((H₁.map φ.op).app F) (𝟙 A)
  have hB := key (𝟙 ((H₁.obj (op B)).obj F)) φ
  simp only [CategoryTheory.Functor.map_id] at hA hB
  calc T₂.map (P.map ((H₁.map φ.op).app F) ×ₘ 𝟙 (P.obj A)) ≫
          homComparisonDatum P H₁ T₁ T₂ e₁ m A F
      = m.inv.app ((H₁.obj (op B)).obj F, A) ≫
          P.map (T₁.map ((H₁.map φ.op).app F ×ₘ 𝟙 A) ≫ evaluation H₁ T₁ e₁ A F) := by
        simp only [homComparisonDatum, Functor.map_comp, ← Category.assoc, hA]
    _ = m.inv.app ((H₁.obj (op B)).obj F, A) ≫
          P.map (T₁.map (𝟙 ((H₁.obj (op B)).obj F) ×ₘ φ) ≫ evaluation H₁ T₁ e₁ B F) := by
        rw [evaluation_dinatural H₁ T₁ e₁ hnat₁ hdin₁ φ F]
    _ = T₂.map (𝟙 (P.obj ((H₁.obj (op B)).obj F)) ×ₘ P.map φ) ≫
          homComparisonDatum P H₁ T₁ T₂ e₁ m B F := by
        simp only [homComparisonDatum, Functor.map_comp, ← Category.assoc, hB]

/-- The comparison of a functor with internal hom is natural in its first argument. -/
theorem homComparison_naturality_source
    (hnat₁ : TensorHomEquivNaturalLeft H₁ T₁ e₁) (hdin₁ : TensorHomEquivDinatural H₁ T₁ e₁)
    (hnat₂ : TensorHomEquivNaturalLeft H₂ T₂ e₂) (hdin₂ : TensorHomEquivDinatural H₂ T₂ e₂)
    {A B : D₁} (φ : A ⟶ B) (F : D₁) :
    P.map ((H₁.map φ.op).app F) ≫ homComparison P H₁ H₂ T₁ T₂ e₁ e₂ m A F =
      homComparison P H₁ H₂ T₁ T₂ e₁ e₂ m B F ≫
        (H₂.map (P.map φ).op).app (P.obj F) := by
  refine (e₂ (P.obj ((H₁.obj (op B)).obj F)) (P.obj A) (P.obj F)).injective ?_
  rw [hnat₂ (P.obj ((H₁.obj (op B)).obj F)) (P.obj ((H₁.obj (op A)).obj F)) (P.obj A) (P.obj F)
      (P.map ((H₁.map φ.op).app F)) (homComparison P H₁ H₂ T₁ T₂ e₁ e₂ m A F),
    hdin₂ (P.obj ((H₁.obj (op B)).obj F)) (P.obj B) (P.obj A) (P.obj F) (P.map φ)
      (homComparison P H₁ H₂ T₁ T₂ e₁ e₂ m B F),
    homComparison_adjoint, homComparison_adjoint]
  exact homComparisonDatum_dinatural P H₁ T₁ T₂ e₁ m hnat₁ hdin₁ φ F

/-- The comparison as a natural transformation of its first argument, from `E ↦ P SheafHom₁(E, F)`
to `E ↦ SheafHom₂(P E, P F)` on `D₁ᵒᵖ`. -/
def homComparisonNatTrans
    (hnat₁ : TensorHomEquivNaturalLeft H₁ T₁ e₁) (hdin₁ : TensorHomEquivDinatural H₁ T₁ e₁)
    (hnat₂ : TensorHomEquivNaturalLeft H₂ T₂ e₂) (hdin₂ : TensorHomEquivDinatural H₂ T₂ e₂)
    (F : D₁) :
    comparisonSourceFunctor P H₁ F ⟶ comparisonTargetFunctor P H₂ F where
  app E := homComparison P H₁ H₂ T₁ T₂ e₁ e₂ m E.unop F
  naturality _ _ f :=
    homComparison_naturality_source P H₁ H₂ T₁ T₂ e₁ e₂ m hnat₁ hdin₁ hnat₂ hdin₂ f.unop F

/-- The component of `homComparisonNatTrans` at `op Z` is the comparison map
`homComparison P H₁ H₂ T₁ T₂ e₁ e₂ m Z F`. -/
@[simp]
theorem homComparisonNatTrans_app
    (hnat₁ : TensorHomEquivNaturalLeft H₁ T₁ e₁) (hdin₁ : TensorHomEquivDinatural H₁ T₁ e₁)
    (hnat₂ : TensorHomEquivNaturalLeft H₂ T₂ e₂) (hdin₂ : TensorHomEquivDinatural H₂ T₂ e₂)
    (F : D₁) (Z : D₁) :
    (homComparisonNatTrans P H₁ H₂ T₁ T₂ e₁ e₂ m hnat₁ hdin₁ hnat₂ hdin₂ F).app (op Z) =
      homComparison P H₁ H₂ T₁ T₂ e₁ e₂ m Z F :=
  rfl

/-- If `A` is a retract of `B` and the comparison `P H(B, F) ⟶ H(P B, P F)` is an isomorphism, then
so is the comparison at `A`. -/
theorem isIso_homComparison_of_retract
    (hnat₁ : TensorHomEquivNaturalLeft H₁ T₁ e₁) (hdin₁ : TensorHomEquivDinatural H₁ T₁ e₁)
    (hnat₂ : TensorHomEquivNaturalLeft H₂ T₂ e₂) (hdin₂ : TensorHomEquivDinatural H₂ T₂ e₂)
    (F : D₁) {A B : D₁} (i : A ⟶ B) (r : B ⟶ A) (hir : i ≫ r = 𝟙 A)
    (hB : IsIso (homComparison P H₁ H₂ T₁ T₂ e₁ e₂ m B F)) :
    IsIso (homComparison P H₁ H₂ T₁ T₂ e₁ e₂ m A F) :=
  DCAG.DerivedCategoryComparisons.isIso_app_of_retract
    (homComparisonNatTrans P H₁ H₂ T₁ T₂ e₁ e₂ m hnat₁ hdin₁ hnat₂ hdin₂ F)
    (X := op A) (Y := op B) ⟨r.op, i.op, by rw [← op_comp, hir, op_id]⟩ hB

end TwoCategoryNaturality

end Transpose

section RingedSpaces

attribute [local instance] HasDerivedCategory.standard

end RingedSpaces

end DCAG.Cohomology.DerivedInternalHomPullback

end
