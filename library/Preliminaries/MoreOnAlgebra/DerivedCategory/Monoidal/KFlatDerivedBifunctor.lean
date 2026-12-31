/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Monoidal/KFlatDerivedBifunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization

/-!
# The monoidal structure of the derived category and the derived tensor bifunctor

Let `A` be an abelian category with a braided tensor product that is additive in each variable, such
that every complex receives a quasi-isomorphism from a K-flat one. The derived category has a
monoidal structure, `CochainComplex.KFlatMonoidal.derivedMonoidal`, made by localization of the
homotopy category of K-flat complexes. It has a derived tensor bifunctor,
`CochainComplex.KFlatBifunctor.derivedBifunctor`. The tensor product of the monoidal structure is
isomorphic to the derived bifunctor.

## Main definitions

* `CochainComplex.KFlatMonoidal.derivedTensorSource`: the bifunctor on K-flat complexes that both
  extend.
* `CochainComplex.KFlatMonoidal.derivedLocalizedTensor`: the tensor product of the localization.
* `CochainComplex.KFlatMonoidal.derivedLocalizedTensorIso`,
  `CochainComplex.KFlatMonoidal.derivedMonoidalTensorIso`: the isomorphism.

## Implementation notes

The two localizations are instance arguments, so that `derivedLocalizedTensor` is by definition the
tensor product of `derivedMonoidal`. The instances of `Lifting₂` are given here, since Mathlib
states them for the synonym `CategoryTheory.LocalizedMonoidal` of the derived category.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Localization CochainComplex.KFlatBifunctor

universe w v u

namespace CochainComplex.KFlatMonoidal

variable (A : Type u) [Category.{v} A] [Abelian A] [MonoidalCategory A]
  [(curriedTensor A).Additive] [∀ X : A, ((curriedTensor A).obj X).Additive]
  [∀ (X₁ X₂ : GradedObject ℤ A), GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X₁)]
  [∀ X₂ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

attribute [local instance] homotopyMonoidal homotopyBraided

section Inclusion

variable [BraidedCategory (CochainComplex A ℤ)]

/-- The K-flat objects of the homotopy category are left K-flat. -/
theorem kFlatObjects_le_kFlatObjectsLeft :
    kFlatObjects (curriedTensor A) ≤ kFlatObjectsLeft (curriedTensor A) :=
  fun _ hX ↦ kFlatLeft_of_kFlat A hX

/-- If every complex receives a quasi-isomorphism from a K-flat one, then every complex receives one
from a left K-flat one. -/
theorem exists_kFlatLeft_quasiIso
    (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
      KFlat (curriedTensor A) P ∧ QuasiIso f)
    (G : CochainComplex A ℤ) :
    ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
      KFlatLeft (curriedTensor A) P ∧ QuasiIso f := by
  obtain ⟨P, f, hP, hf⟩ := hres G
  exact ⟨P, f, kFlatLeft_of_kFlat A hP, hf⟩

end Inclusion

section Comparison

variable [HasDerivedCategory.{w} A] [BraidedCategory (CochainComplex A ℤ)]
  [(kFlatQ (curriedTensor A)).IsLocalization (kFlatQuasiIso (curriedTensor A))]
  [(kFlatQLeft (curriedTensor A)).IsLocalization (kFlatQuasiIsoLeft (curriedTensor A))]

/-- The tensor product of K-flat objects of the homotopy category, with values in the derived
category. It is an abbreviation, since it is a composite of functors of Mathlib. -/
abbrev derivedTensorSource : (kFlatObjects (curriedTensor A)).FullSubcategory ⥤
    (kFlatObjects (curriedTensor A)).FullSubcategory ⥤ DerivedCategory A :=
  curriedTensor ((kFlatObjects (curriedTensor A)).FullSubcategory) ⋙
    (Functor.whiskeringRight _ _ _).obj (kFlatQ (curriedTensor A))

/-- The tensor product of the localization of the K-flat objects, as a bifunctor on the derived
category. It is an abbreviation, since it is a bifunctor of Mathlib. -/
abbrev derivedLocalizedTensor :
    DerivedCategory A ⥤ DerivedCategory A ⥤ DerivedCategory A :=
  Localization.Monoidal.tensorBifunctor (kFlatQ (curriedTensor A))
    (kFlatQuasiIso (curriedTensor A))
    (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _)))

/-- The bifunctor `derivedLocalizedTensor` extends `derivedTensorSource`. -/
@[instance_reducible]
def derivedLocalizedTensorLifting :
    Localization.Lifting₂ (kFlatQ (curriedTensor A)) (kFlatQ (curriedTensor A))
      (kFlatQuasiIso (curriedTensor A)) (kFlatQuasiIso (curriedTensor A))
      (derivedTensorSource A) (derivedLocalizedTensor A) :=
  inferInstanceAs (Localization.Lifting₂
    (Localization.Monoidal.toMonoidalCategory (kFlatQ (curriedTensor A))
      (kFlatQuasiIso (curriedTensor A)) (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _))))
    (Localization.Monoidal.toMonoidalCategory (kFlatQ (curriedTensor A))
      (kFlatQuasiIso (curriedTensor A)) (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _))))
    (kFlatQuasiIso (curriedTensor A)) (kFlatQuasiIso (curriedTensor A))
    (curriedTensor _ ⋙ (Functor.whiskeringRight _ _
      (CategoryTheory.LocalizedMonoidal (kFlatQ (curriedTensor A))
        (kFlatQuasiIso (curriedTensor A))
        (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _))))).obj
      (Localization.Monoidal.toMonoidalCategory (kFlatQ (curriedTensor A))
        (kFlatQuasiIso (curriedTensor A))
        (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _)))))
    (Localization.Monoidal.tensorBifunctor (kFlatQ (curriedTensor A))
      (kFlatQuasiIso (curriedTensor A))
      (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _)))))

/-- The bifunctor `derivedBifunctor` extends `derivedTensorSource`. -/
@[instance_reducible]
def derivedBifunctorLiftingKFlatQ :
    Localization.Lifting₂ (kFlatQ (curriedTensor A)) (kFlatQ (curriedTensor A))
      (kFlatQuasiIso (curriedTensor A)) (kFlatQuasiIso (curriedTensor A))
      (derivedTensorSource A) (derivedBifunctor (curriedTensor A)) where
  iso := ((Functor.whiskeringLeft _ _ _).obj
      (ObjectProperty.ιOfLE (kFlatObjects_le_kFlatObjectsLeft A))).mapIso
    (Localization.Lifting₂.iso (kFlatQLeft (curriedTensor A)) (kFlatQ (curriedTensor A))
      (kFlatQuasiIsoLeft (curriedTensor A)) (kFlatQuasiIso (curriedTensor A))
      (kFlatToDerived (curriedTensor A)) (derivedBifunctor (curriedTensor A)))

attribute [local instance] derivedLocalizedTensorLifting derivedBifunctorLiftingKFlatQ

/-- The tensor product of the localization is isomorphic to the derived tensor bifunctor. -/
def derivedLocalizedTensorIso :
    derivedLocalizedTensor A ≅ derivedBifunctor (curriedTensor A) :=
  Localization.lift₂NatIso (kFlatQ (curriedTensor A)) (kFlatQ (curriedTensor A))
    (kFlatQuasiIso (curriedTensor A)) (kFlatQuasiIso (curriedTensor A))
    (derivedTensorSource A) (derivedTensorSource A) (derivedLocalizedTensor A)
    (derivedBifunctor (curriedTensor A)) (Iso.refl _)

end Comparison

section Monoidal

variable [HasDerivedCategory.{w} A] [BraidedCategory (CochainComplex A ℤ)]
  (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
    KFlat (curriedTensor A) P ∧ QuasiIso f)

include hres in
/-- The tensor product of `derivedMonoidal` is `derivedLocalizedTensor`. -/
theorem curriedTensor_derivedMonoidal :
    letI := kFlatQ_isLocalization (curriedTensor A) hres
    @curriedTensor (DerivedCategory A) _ (derivedMonoidal A hres) =
      derivedLocalizedTensor A := rfl

include hres in
/-- The tensor product of the monoidal derived category is isomorphic to the derived tensor
bifunctor. -/
def derivedMonoidalTensorIso :
    letI := kFlatQ_isLocalization (curriedTensor A) hres
    letI := kFlatQLeft_isLocalization (curriedTensor A) (exists_kFlatLeft_quasiIso A hres)
    @curriedTensor (DerivedCategory A) _ (derivedMonoidal A hres) ≅
      derivedBifunctor (curriedTensor A) :=
  letI := kFlatQ_isLocalization (curriedTensor A) hres
  letI := kFlatQLeft_isLocalization (curriedTensor A) (exists_kFlatLeft_quasiIso A hres)
  eqToIso (curriedTensor_derivedMonoidal A hres) ≪≫ derivedLocalizedTensorIso A

end Monoidal

end CochainComplex.KFlatMonoidal
