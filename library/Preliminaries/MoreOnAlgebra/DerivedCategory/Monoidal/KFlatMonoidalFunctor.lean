/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Monoidal/KFlatMonoidalFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedMonoidalStructure
public import Preliminaries.CohomologyOfSheaves.InternalHom.MonoidalStructure
public import Preliminaries.MoreOnAlgebra.MapHomologicalComplexMonoidal

/-!
# Monoidal functors on derived categories

Let `A` and `B` be abelian categories with a tensor product such that the derived categories are
monoidal by `CochainComplex.KFlatMonoidal.derivedMonoidal`. Let `F : A ⥤ B` be an additive monoidal
functor that preserves the coproducts in total complexes. Then `F` gives a monoidal functor on the
homotopy categories. If `F` preserves K-flat complexes, it gives one on the K-flat objects, and
every functor `D(A) ⥤ D(B)` that is `F` on K-flat complexes is monoidal.

## Main definitions

* `CochainComplex.KFlatMonoidal.mapHomotopyCategoryMonoidal`: the monoidal structure on the homotopy
  categories.
* `CochainComplex.KFlatMonoidal.kFlatLift`, `CochainComplex.KFlatMonoidal.kFlatLiftMonoidal`: the
  functor on K-flat objects and its monoidal structure.
* `CochainComplex.KFlatMonoidal.derivedFunctorMonoidal`: the monoidal structure on a functor
  `D(A) ⥤ D(B)` that is `F` on K-flat complexes.

## Main results

* `CochainComplex.KFlatMonoidal.derivedFunctorMonoidal_μ`: the tensorator on K-flat objects.

## Implementation notes

The monoidal structures are no instances. `HomotopyLocalized` and `DerivedLocalized` are synonyms of
the homotopy and the derived category that carry them.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CochainComplex.KFlatBifunctor

universe w w' v₁ v₂ u₁ u₂

namespace CochainComplex.KFlatMonoidal

attribute [local instance] homotopyMonoidal

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [MonoidalCategory A]
  [(curriedTensor A).Additive] [∀ X : A, ((curriedTensor A).obj X).Additive]
  [∀ X₁ X₂ : GradedObject ℤ A, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X₁)]
  [∀ X₂ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [MonoidalCategory B]
  [(curriedTensor B).Additive] [∀ X : B, ((curriedTensor B).obj X).Additive]
  [∀ X₁ X₂ : GradedObject ℤ B, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : B, PreservesColimit (Functor.empty.{0} B) ((curriedTensor B).obj X₁)]
  [∀ X₂ : B, PreservesColimit (Functor.empty.{0} B) ((curriedTensor B).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ B, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ B, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ B, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  (F : A ⥤ B) [F.Additive] [F.Monoidal]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹'
      {n})) F]

/-- The functor `F.mapHomotopyCategory` between the synonyms of the homotopy categories. It is an
abbreviation, since the lemmas on `F.mapHomotopyCategory` are used for it. -/
abbrev _root_.CategoryTheory.Functor.mapHomotopyCategoryLocalized :
    HomotopyLocalized A ⥤ HomotopyLocalized B :=
  F.mapHomotopyCategory (ComplexShape.up ℤ)

/-- The functor on homotopy categories extends that on complexes. -/
@[instance_reducible]
def mapHomotopyCategoryLifting :
    Localization.Lifting
      (Localization.Monoidal.toMonoidalCategory (HomotopyCategory.quotient A (ComplexShape.up ℤ))
        (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
        (Iso.refl (homotopyUnit A)))
      (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        Localization.Monoidal.toMonoidalCategory
          (HomotopyCategory.quotient B (ComplexShape.up ℤ))
          (HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ))
          (Iso.refl (homotopyUnit B)))
      F.mapHomotopyCategoryLocalized :=
  ⟨F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)⟩

/-- The functor `F.mapHomotopyCategory` is monoidal. -/
@[instance_reducible]
def mapHomotopyCategoryMonoidal : (F.mapHomotopyCategory (ComplexShape.up ℤ)).Monoidal :=
  letI := mapHomotopyCategoryLifting F
  (Localization.Monoidal.functorMonoidalOfComp
    (Localization.Monoidal.toMonoidalCategory (HomotopyCategory.quotient A (ComplexShape.up ℤ))
      (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
      (Iso.refl (homotopyUnit A)))
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
    F.mapHomotopyCategoryLocalized
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      Localization.Monoidal.toMonoidalCategory
        (HomotopyCategory.quotient B (ComplexShape.up ℤ))
        (HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ))
        (Iso.refl (homotopyUnit B))) : F.mapHomotopyCategoryLocalized.Monoidal)

/-- The tensorator of a functor `Φ` between localizations that extends a monoidal functor `P`. -/
private lemma functorMonoidalOfComp_μ_toMonoidalCategory
    {C C₂ D₁ D₂ : Type*} [Category C] [Category C₂] [Category D₁] [Category D₂]
    [MonoidalCategory C] [MonoidalCategory C₂]
    (L₁ : C ⥤ D₁) (W₁ : MorphismProperty C) [W₁.IsMonoidal] [L₁.IsLocalization W₁]
    (L₂ : C₂ ⥤ D₂) (W₂ : MorphismProperty C₂) [W₂.IsMonoidal] [L₂.IsLocalization W₂]
    (P : C ⥤ C₂) [P.Monoidal]
    (Φ : LocalizedMonoidal L₁ W₁ (Iso.refl (L₁.obj (𝟙_ C))) ⥤
      LocalizedMonoidal L₂ W₂ (Iso.refl (L₂.obj (𝟙_ C₂))))
    [Localization.Lifting (Localization.Monoidal.toMonoidalCategory L₁ W₁ (Iso.refl _)) W₁
      (P ⋙ Localization.Monoidal.toMonoidalCategory L₂ W₂ (Iso.refl _)) Φ] (X Y : C) :
    letI := Localization.Monoidal.functorMonoidalOfComp
      (Localization.Monoidal.toMonoidalCategory L₁ W₁ (Iso.refl _)) W₁ Φ
      (P ⋙ Localization.Monoidal.toMonoidalCategory L₂ W₂ (Iso.refl _))
    letI e := Localization.Lifting.iso
      (Localization.Monoidal.toMonoidalCategory L₁ W₁ (Iso.refl _)) W₁
      (P ⋙ Localization.Monoidal.toMonoidalCategory L₂ W₂ (Iso.refl _)) Φ
    Functor.LaxMonoidal.μ Φ (L₁.obj X) (L₁.obj Y) =
      (e.hom.app X ⊗ₘ e.hom.app Y) ≫
        (Localization.Monoidal.μ L₂ W₂ (Iso.refl _) (P.obj X) (P.obj Y)).hom ≫
        L₂.map (Functor.LaxMonoidal.μ P X Y) ≫ e.inv.app (X ⊗ Y) ≫
        Φ.map (Localization.Monoidal.μ L₁ W₁ (Iso.refl _) X Y).inv := by
  refine (Localization.Monoidal.functorMonoidalOfComp_μ
    (Localization.Monoidal.toMonoidalCategory L₁ W₁ (Iso.refl _)) W₁ Φ
    (P ⋙ Localization.Monoidal.toMonoidalCategory L₂ W₂ (Iso.refl _)) X Y).trans ?_
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (Functor.LaxMonoidal.comp_μ _ _ _ _)).trans
    (Category.assoc _ _ _))

/-- The tensorator of `mapHomotopyCategoryMonoidal` on two complexes is that of
`F.mapHomologicalComplex`, up to `homotopyMu` and `Functor.mapHomotopyCategoryFactors`. -/
lemma mapHomotopyCategoryMonoidal_μ (K L : CochainComplex A ℤ) :
    @Functor.LaxMonoidal.μ _ _ _ _ _ _ (F.mapHomotopyCategory (ComplexShape.up ℤ))
        (mapHomotopyCategoryMonoidal F).toLaxMonoidal
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L) =
      ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K ⊗ₘ
          (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app L) ≫
        (homotopyMu B ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)).hom ≫
        (HomotopyCategory.quotient B (ComplexShape.up ℤ)).map
          (Functor.LaxMonoidal.μ (F.mapHomologicalComplex (ComplexShape.up ℤ)) K L) ≫
        (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app (K ⊗ L) ≫
        (F.mapHomotopyCategory (ComplexShape.up ℤ)).map (homotopyMu A K L).inv := by
  let := mapHomotopyCategoryLifting F
  exact functorMonoidalOfComp_μ_toMonoidalCategory
    (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
    (HomotopyCategory.quotient B (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ))
    (F.mapHomologicalComplex (ComplexShape.up ℤ)) F.mapHomotopyCategoryLocalized K L

variable (hF : ∀ K : CochainComplex A ℤ,
  _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) K →
    _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor B)
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))

/-- The functor `F.mapHomotopyCategory` on the K-flat objects. -/
def kFlatLift :
    (kFlatObjects (curriedTensor A)).FullSubcategory ⥤
      (kFlatObjects (curriedTensor B)).FullSubcategory :=
  (kFlatObjects (curriedTensor B)).lift
    ((kFlatObjects (curriedTensor A)).ι ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ))
    (fun X ↦ hF X.obj.as X.property)

/-- The functor `kFlatLift F hF` is monoidal. -/
@[instance_reducible]
def kFlatLiftMonoidal : (kFlatLift F hF).Monoidal :=
  letI := mapHomotopyCategoryMonoidal F
  ObjectProperty.liftMonoidal _ _ _

variable [BraidedCategory (CochainComplex A ℤ)] [BraidedCategory (CochainComplex B ℤ)]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]
  (hresA : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
    _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) P ∧ QuasiIso f)
  (hresB : ∀ G : CochainComplex B ℤ, ∃ (P : CochainComplex B ℤ) (f : P ⟶ G),
    _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor B) P ∧ QuasiIso f)
  (Φ : DerivedCategory A ⥤ DerivedCategory B)
  (e : kFlatQ (curriedTensor A) ⋙ Φ ≅ kFlatLift F hF ⋙ kFlatQ (curriedTensor B))

/-- The functor `Φ` between the synonyms of the derived categories. It is an abbreviation, since it
is `Φ`. -/
abbrev derivedFunctorLocalized : DerivedLocalized A hresA ⥤ DerivedLocalized B hresB := Φ

/-- The functor `Φ` extends `kFlatLift F hF`. -/
@[instance_reducible]
def derivedFunctorLifting :
    letI := kFlatQ_isLocalization (curriedTensor A) hresA
    letI := kFlatQ_isLocalization (curriedTensor B) hresB
    Localization.Lifting
      (Localization.Monoidal.toMonoidalCategory (kFlatQ (curriedTensor A))
        (kFlatQuasiIso (curriedTensor A))
        (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _))))
      (kFlatQuasiIso (curriedTensor A))
      (kFlatLift F hF ⋙
        Localization.Monoidal.toMonoidalCategory (kFlatQ (curriedTensor B))
          (kFlatQuasiIso (curriedTensor B))
          (Iso.refl ((kFlatQ (curriedTensor B)).obj (𝟙_ _))))
      (derivedFunctorLocalized hresA hresB Φ) :=
  ⟨e⟩

/-- A functor `Φ : D(A) ⥤ D(B)` that is `F` on K-flat complexes is monoidal. -/
@[instance_reducible]
def derivedFunctorMonoidal :
    letI := derivedMonoidal A hresA
    letI := derivedMonoidal B hresB
    Φ.Monoidal :=
  letI := kFlatQ_isLocalization (curriedTensor A) hresA
  letI := kFlatQ_isLocalization (curriedTensor B) hresB
  letI := kFlatLiftMonoidal F hF
  letI := derivedFunctorLifting F hF hresA hresB Φ e
  (Localization.Monoidal.functorMonoidalOfComp
    (Localization.Monoidal.toMonoidalCategory (kFlatQ (curriedTensor A))
      (kFlatQuasiIso (curriedTensor A))
      (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _))))
    (kFlatQuasiIso (curriedTensor A))
    (derivedFunctorLocalized hresA hresB Φ)
    (kFlatLift F hF ⋙
      Localization.Monoidal.toMonoidalCategory (kFlatQ (curriedTensor B))
        (kFlatQuasiIso (curriedTensor B))
        (Iso.refl ((kFlatQ (curriedTensor B)).obj (𝟙_ _)))) :
      (derivedFunctorLocalized hresA hresB Φ).Monoidal)

/-- The tensorator of `derivedFunctorMonoidal` on two K-flat objects is that of `kFlatLift F hF`, up
to `e` and the tensorators of the localizations. -/
lemma derivedFunctorMonoidal_μ (X Y : (kFlatObjects (curriedTensor A)).FullSubcategory) :
    letI := kFlatQ_isLocalization (curriedTensor A) hresA
    letI := kFlatQ_isLocalization (curriedTensor B) hresB
    letI := derivedMonoidal A hresA
    letI := derivedMonoidal B hresB
    letI := derivedFunctorMonoidal F hF hresA hresB Φ e
    letI := kFlatLiftMonoidal F hF
    Functor.LaxMonoidal.μ Φ ((kFlatQ (curriedTensor A)).obj X) ((kFlatQ (curriedTensor A)).obj Y) =
      (e.hom.app X ⊗ₘ e.hom.app Y) ≫
        (Localization.Monoidal.μ (kFlatQ (curriedTensor B)) (kFlatQuasiIso (curriedTensor B))
          (Iso.refl ((kFlatQ (curriedTensor B)).obj (𝟙_ _)))
          ((kFlatLift F hF).obj X) ((kFlatLift F hF).obj Y)).hom ≫
        (kFlatQ (curriedTensor B)).map (Functor.LaxMonoidal.μ (kFlatLift F hF) X Y) ≫
        e.inv.app (X ⊗ Y) ≫
        Φ.map (Localization.Monoidal.μ (kFlatQ (curriedTensor A)) (kFlatQuasiIso (curriedTensor A))
          (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _))) X Y).inv := by
  let := kFlatQ_isLocalization (curriedTensor A) hresA
  let := kFlatQ_isLocalization (curriedTensor B) hresB
  let := kFlatLiftMonoidal F hF
  let := derivedFunctorLifting F hF hresA hresB Φ e
  exact functorMonoidalOfComp_μ_toMonoidalCategory _ _ _ _ (kFlatLift F hF)
    (derivedFunctorLocalized hresA hresB Φ) X Y

end CochainComplex.KFlatMonoidal
