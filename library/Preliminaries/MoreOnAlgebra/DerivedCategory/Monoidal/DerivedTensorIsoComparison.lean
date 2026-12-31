/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Monoidal/DerivedTensorIsoComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatDerivedBifunctor
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedComparison

/-!
# The derived tensor product on K-flat complexes

The tensor product of the monoidal derived category is isomorphic to the derived tensor bifunctor by
`CochainComplex.KFlatMonoidal.derivedMonoidalTensorIso`. This file computes the isomorphism on a
pair of K-flat complexes, on which both are the class of the tensor product of the complexes.

## Main definitions

* `CochainComplex.KFlatMonoidal.derivedTensorCompare`: the isomorphism on a pair of objects.

## Main results

* `CochainComplex.KFlatMonoidal.derivedTensorCompare_comp_comparison`,
  `CochainComplex.KFlatMonoidal.derivedMonoidalTensorIso_hom_app_app_comp_comparisonRight`: the
  isomorphism on K-flat complexes.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CochainComplex.KFlatMonoidal

open CochainComplex.KFlatBifunctor

universe w v u

variable (A : Type u) [Category.{v} A] [Abelian A] [MonoidalCategory A]
  [(curriedTensor A).Additive] [∀ X : A, ((curriedTensor A).obj X).Additive]
  [∀ (X₁ X₂ : GradedObject ℤ A), GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X₁)]
  [∀ X₂ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

attribute [local instance] homotopyMonoidal homotopyBraided

section Comparison

variable [HasDerivedCategory.{w} A] [BraidedCategory (CochainComplex A ℤ)]
  [(kFlatQ (curriedTensor A)).IsLocalization (kFlatQuasiIso (curriedTensor A))]
  [(kFlatQLeft (curriedTensor A)).IsLocalization (kFlatQuasiIsoLeft (curriedTensor A))]

attribute [local instance] derivedLocalizedTensorLifting derivedBifunctorLiftingKFlatQ

/-- On a pair of K-flat objects of the homotopy category, `derivedLocalizedTensorIso` is the
tensorator of the localization, followed by the inverse of `derivedBifunctorComparisonIso`. -/
private theorem derivedLocalizedTensorIso_hom_app_app
    (X Y : (kFlatObjects (curriedTensor A)).FullSubcategory) :
    ((derivedLocalizedTensorIso A).hom.app ((kFlatQ (curriedTensor A)).obj X)).app
        ((kFlatQ (curriedTensor A)).obj Y) =
      (Localization.Monoidal.μ (kFlatQ (curriedTensor A)) (kFlatQuasiIso (curriedTensor A))
          (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _))) X Y).hom ≫
        ((derivedBifunctorComparisonIso (curriedTensor A)).inv.app
          ((ObjectProperty.ιOfLE (kFlatObjects_le_kFlatObjectsLeft A)).obj X)).app Y := by
  refine (Localization.lift₂NatTrans_app_app (kFlatQ (curriedTensor A)) (kFlatQ (curriedTensor A))
    (kFlatQuasiIso (curriedTensor A)) (kFlatQuasiIso (curriedTensor A))
    (derivedTensorSource A) (derivedTensorSource A) (derivedLocalizedTensor A)
    (derivedBifunctor (curriedTensor A)) (Iso.refl _).hom X Y).trans ?_
  exact congrArg (_ ≫ ·) (Category.id_comp _)

/-- On a pair of K-flat complexes, `derivedLocalizedTensorIso` followed by `comparison` is the
composite of the tensorators of the two localizations, up to the isomorphism of `Q` with the
composite through the homotopy category. -/
theorem derivedLocalizedTensorIso_hom_app_app_comp_comparison {K L : CochainComplex A ℤ}
    (hK : KFlat (curriedTensor A) K) (hL : KFlat (curriedTensor A) L) :
    ((derivedLocalizedTensorIso A).hom.app (DerivedCategory.Q.obj K)).app
          (DerivedCategory.Q.obj L) ≫
        (comparison (curriedTensor A) K L (kFlatLeft_of_kFlat A hK) hL).hom =
      ((derivedLocalizedTensor A).map ((DerivedCategory.quotientCompQhIso A).inv.app K)).app
          (DerivedCategory.Q.obj L) ≫
        ((derivedLocalizedTensor A).obj ((DerivedCategory.Qh (C := A)).obj
          ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K))).map
          ((DerivedCategory.quotientCompQhIso A).inv.app L) ≫
        (Localization.Monoidal.μ (kFlatQ (curriedTensor A)) (kFlatQuasiIso (curriedTensor A))
          (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _)))
          (⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K, hK⟩ :
            (kFlatObjects (curriedTensor A)).FullSubcategory)
          (⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L, hL⟩ :
            (kFlatObjects (curriedTensor A)).FullSubcategory)).hom ≫
        (DerivedCategory.Qh (C := A)).map (homotopyMu A K L).hom ≫
        (DerivedCategory.quotientCompQhIso A).hom.app (K ⊗ L) := by
  have n1 := NatTrans.congr_app ((derivedLocalizedTensorIso A).hom.naturality
    ((DerivedCategory.quotientCompQhIso A).inv.app K)) (DerivedCategory.Q.obj L)
  have n2 := ((derivedLocalizedTensorIso A).hom.app ((DerivedCategory.Qh (C := A)).obj
    ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K))).naturality
      ((DerivedCategory.quotientCompQhIso A).inv.app L)
  simp only [NatTrans.comp_app] at n1
  simp only [comparison, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
    Iso.app_inv]
  have r' : ((derivedLocalizedTensorIso A).hom.app ((DerivedCategory.Qh (C := A)).obj
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K))).app
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).obj L) ≫
        ((derivedBifunctorComparisonIso (curriedTensor A)).hom.app
          ⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K, kFlatLeft_of_kFlat A hK⟩).app
          ⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L, hL⟩ =
      (Localization.Monoidal.μ (kFlatQ (curriedTensor A)) (kFlatQuasiIso (curriedTensor A))
          (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _)))
          (⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K, hK⟩ :
            (kFlatObjects (curriedTensor A)).FullSubcategory)
          (⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L, hL⟩ :
            (kFlatObjects (curriedTensor A)).FullSubcategory)).hom := by
    refine (congrArg (· ≫ _) (derivedLocalizedTensorIso_hom_app_app A
      (⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K, hK⟩ :
        (kFlatObjects (curriedTensor A)).FullSubcategory)
      (⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L, hL⟩ :
        (kFlatObjects (curriedTensor A)).FullSubcategory))).trans
      ((Category.assoc _ _ _).trans ((congrArg _ (((derivedBifunctorComparisonIso
        (curriedTensor A)).app _).app _).inv_hom_id).trans (Category.comp_id _)))
  rw [← reassoc_of% n1, ← reassoc_of% n2]
  exact congrArg (fun x ↦ _ ≫ _ ≫ x) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) r'))

end Comparison

section Monoidal

variable [HasDerivedCategory.{w} A] [BraidedCategory (CochainComplex A ℤ)]
  (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
    KFlat (curriedTensor A) P ∧ QuasiIso f)

include hres in
/-- The isomorphism `derivedMonoidalTensorIso` is `derivedLocalizedTensorIso`. -/
theorem derivedMonoidalTensorIso_hom :
    letI := kFlatQ_isLocalization (curriedTensor A) hres
    letI := kFlatQLeft_isLocalization (curriedTensor A) (exists_kFlatLeft_quasiIso A hres)
    (derivedMonoidalTensorIso A hres).hom = (derivedLocalizedTensorIso A).hom :=
  let := kFlatQ_isLocalization (curriedTensor A) hres
  let := kFlatQLeft_isLocalization (curriedTensor A) (exists_kFlatLeft_quasiIso A hres)
  (congrArg (fun m : @curriedTensor (DerivedCategory A) _ (derivedMonoidal A hres) ⟶
        derivedLocalizedTensor A ↦ m ≫ (derivedLocalizedTensorIso A).hom)
      (eqToHom_refl _ (curriedTensor_derivedMonoidal A hres))).trans (Category.id_comp _)

include hres in
/-- The map from the tensor product of two objects in the monoidal derived category to the value of
the derived tensor bifunctor. -/
def derivedTensorCompare (X Y : DerivedCategory A) :
    letI := kFlatQ_isLocalization (curriedTensor A) hres
    letI := kFlatQLeft_isLocalization (curriedTensor A) (exists_kFlatLeft_quasiIso A hres)
    letI := derivedMonoidal A hres
    X ⊗ Y ⟶ ((derivedBifunctor (curriedTensor A)).obj X).obj Y :=
  letI := kFlatQ_isLocalization (curriedTensor A) hres
  letI := kFlatQLeft_isLocalization (curriedTensor A) (exists_kFlatLeft_quasiIso A hres)
  ((derivedLocalizedTensorIso A).hom.app X).app Y

include hres in
/-- On a pair of K-flat complexes, `derivedTensorCompare` followed by `comparison` is
`derivedTensorIso`. -/
theorem derivedTensorCompare_comp_comparison {K L : CochainComplex A ℤ}
    (hK : KFlat (curriedTensor A) K) (hL : KFlat (curriedTensor A) L) :
    letI := kFlatQ_isLocalization (curriedTensor A) hres
    letI := kFlatQLeft_isLocalization (curriedTensor A) (exists_kFlatLeft_quasiIso A hres)
    derivedTensorCompare A hres (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) ≫
        (comparison (curriedTensor A) K L (kFlatLeft_of_kFlat A hK) hL).hom =
      (derivedTensorIso A hres hK hL).hom := by
  let := kFlatQ_isLocalization (curriedTensor A) hres
  let := kFlatQLeft_isLocalization (curriedTensor A) (exists_kFlatLeft_quasiIso A hres)
  let := derivedMonoidal A hres
  exact (derivedLocalizedTensorIso_hom_app_app_comp_comparison A hK hL).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (MonoidalCategory.tensorHom_def _ _).symm))

include hres in
/-- On a pair of K-flat complexes, `derivedMonoidalTensorIso` followed by `comparisonRight` is
`derivedTensorIso`. -/
theorem derivedMonoidalTensorIso_hom_app_app_comp_comparisonRight {K L : CochainComplex A ℤ}
    (hK : KFlat (curriedTensor A) K) (hL : KFlat (curriedTensor A) L) :
    letI := kFlatQ_isLocalization (curriedTensor A) hres
    letI := kFlatQLeft_isLocalization (curriedTensor A) (exists_kFlatLeft_quasiIso A hres)
    letI := derivedMonoidal A hres
    ((derivedMonoidalTensorIso A hres).hom.app (DerivedCategory.Q.obj K)).app
          (DerivedCategory.Q.obj L) ≫
        (comparisonRight (curriedTensor A) K L hL).hom =
      (derivedTensorIso A hres hK hL).hom := by
  let := kFlatQ_isLocalization (curriedTensor A) hres
  let := kFlatQLeft_isLocalization (curriedTensor A) (exists_kFlatLeft_quasiIso A hres)
  rw [comparisonRight_eq_comparison _ K L (kFlatLeft_of_kFlat A hK) hL]
  exact (Category.assoc _ _ _).trans ((Category.id_comp _).trans
    (derivedTensorCompare_comp_comparison A hres hK hL))

end Monoidal

end CochainComplex.KFlatMonoidal
