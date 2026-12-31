/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/SerreSubcategoryModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelEquivalence
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparison

/-!
# `D_B(A)` and the choice of the derived category

An instance of `HasDerivedCategory A` is a choice of the localization `D(A)`, and
`DCAG.Perfect.derivedEquivalence` compares two choices. It commutes with cohomology and restricts to
an equivalence of the subcategories `D_B(A)`.

## Main definitions

* `DCAG.DerivedModel.modelHomologyFunctorIso`: the comparison commutes with cohomology.
* `DCAG.DerivedModel.derivedCategoryBModelEquiv`: the equivalence of `D_B(A)` for two choices.

## Main results

* `DCAG.DerivedModel.derivedCategoryB_modelEquiv_functor_obj_iff`: an object lies in `D_B(A)` if and
  only if its image does.
* `DCAG.DerivedModel.derivedCategoryBModelEquiv_functor_additive`: the equivalence is additive.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Perfect (derivedEquivalence)

universe w z v u

namespace DCAG.DerivedModel

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The comparison of two choices of the derived category commutes with cohomology. -/
def modelHomologyFunctorIso (h₁ : HasDerivedCategory.{w} A) (h₂ : HasDerivedCategory.{z} A)
    (n : ℤ) :
    (derivedEquivalence h₁ h₂).functor ⋙ @DerivedCategory.homologyFunctor A _ _ h₂ n ≅
      @DerivedCategory.homologyFunctor A _ _ h₁ n :=
  letI : Localization.Lifting (@DerivedCategory.Q A _ _ h₁)
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n)
      ((derivedEquivalence h₁ h₂).functor ⋙ @DerivedCategory.homologyFunctor A _ _ h₂ n) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (modelCompQIso h₁ h₂)
        (@DerivedCategory.homologyFunctor A _ _ h₂ n) ≪≫
      @DerivedCategory.homologyFunctorFactors A _ _ h₂ n⟩
  letI : Localization.Lifting (@DerivedCategory.Q A _ _ h₁)
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n)
      (@DerivedCategory.homologyFunctor A _ _ h₁ n) :=
    ⟨@DerivedCategory.homologyFunctorFactors A _ _ h₁ n⟩
  Localization.liftNatIso (@DerivedCategory.Q A _ _ h₁)
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n)
    (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n)
    ((derivedEquivalence h₁ h₂).functor ⋙ @DerivedCategory.homologyFunctor A _ _ h₂ n)
    (@DerivedCategory.homologyFunctor A _ _ h₁ n) (Iso.refl _)

/-- For a second choice of the derived category, an object lies in `D_B(A)` if and only if its image
under the comparison does. -/
theorem derivedCategoryB_modelEquiv_functor_obj_iff (B : ObjectProperty A)
    [B.IsClosedUnderIsomorphisms] (h₁ : HasDerivedCategory.{w} A)
    (h₂ : HasDerivedCategory.{z} A) (K : @DerivedCategory A _ _ h₁) :
    @DerivedCategoryB.derivedCategoryB A _ _ h₂ B ((derivedEquivalence h₁ h₂).functor.obj K) ↔
      @DerivedCategoryB.derivedCategoryB A _ _ h₁ B K :=
  forall_congr' fun n ↦
    B.prop_iff_of_iso ((modelHomologyFunctorIso h₁ h₂ n).app K)

/-- The comparison of two choices of the derived category restricts to an equivalence of the
subcategories `D_B(A)`. -/
def derivedCategoryBModelEquiv (B : ObjectProperty A) [B.IsClosedUnderIsomorphisms]
    (h₁ : HasDerivedCategory.{w} A) (h₂ : HasDerivedCategory.{z} A) :
    (@DerivedCategoryB.derivedCategoryB A _ _ h₁ B).FullSubcategory ≌
      (@DerivedCategoryB.derivedCategoryB A _ _ h₂ B).FullSubcategory :=
  haveI : (@DerivedCategoryB.derivedCategoryB A _ _ h₂ B).IsClosedUnderIsomorphisms :=
    ⟨fun {_ _} e hK n ↦ B.prop_of_iso
      ((@DerivedCategory.homologyFunctor A _ _ h₂ n).mapIso e) (hK n)⟩
  (derivedEquivalence h₁ h₂).congrFullSubcategory
    (funext fun K ↦ propext (derivedCategoryB_modelEquiv_functor_obj_iff B h₁ h₂ K))

/-- The equivalence of the subcategories `D_B(A)` for two choices of the derived category is
additive.

It is no instance: `B` is often given over a category equal to `A` only by unfolding, as
`SheafOfModules.isQuasicoherent` over `X.Modules`. -/
theorem derivedCategoryBModelEquiv_functor_additive (B : ObjectProperty A)
    [B.IsClosedUnderIsomorphisms] (h₁ : HasDerivedCategory.{w} A)
    (h₂ : HasDerivedCategory.{z} A) : (derivedCategoryBModelEquiv B h₁ h₂).functor.Additive where
  map_add := InducedCategory.hom_ext (modelEquiv_functor_additive h₁ h₂).map_add

end DCAG.DerivedModel

end
