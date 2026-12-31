/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Bridge/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategoryModel
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModelShiftedHom
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModelTargetIso
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparison
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonExactFunctor
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonQuotient
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelEquivalence

/-!
# The equivalence of two models of the derived category

Two models of the derived category of an abelian category are equivalent by
`DCAG.Perfect.derivedEquivalence`. The equivalence is one of triangulated categories, compatible
with the localization functors. For a Grothendieck abelian category it is isomorphic to the
equivalence `DCAG.Injectives.grothendieckModelEquiv`.

## Main definitions

* `DCAG.DerivedModel.grothendieckModelEquivFunctorIso`: the isomorphism of the two equivalences.
* `AlgebraicGeometry.Scheme.Modules.derivedModelEquiv`: the equivalence of the standard model with
  the locally small one, for the modules on a scheme.

## Main results

* `DCAG.DerivedModel.modelEquiv_isTriangulated`: the equivalence is triangulated.
-/

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory Category Functor Limits
open DCAG.Perfect (derivedEquivalence)

universe u v w z

namespace DCAG.DerivedModel

section OneModel

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The shifts of a model of the derived category are additive. -/
theorem shiftFunctor_additive (h : HasDerivedCategory.{w} C) (n : ℤ) :
    (shiftFunctor (@DerivedCategory C _ _ h) n).Additive := by
  let := h
  infer_instance

end OneModel

section TwoModels

variable {C : Type u} [Category.{v} C] [Abelian C]
  (h₁ : HasDerivedCategory.{w} C) (h₂ : HasDerivedCategory.{z} C)

attribute [instance] DCAG.Perfect.derivedEquivalenceCommShift

/-- The isomorphism of the two localizations of the homotopy category commutes with the shift. -/
instance commShift_compUniqFunctor_Qh_hom :
    NatTrans.CommShift (Localization.compUniqFunctor (@DerivedCategory.Qh C _ _ h₁)
      (@DerivedCategory.Qh C _ _ h₂) (HomotopyCategory.subcategoryAcyclic C).trW).hom ℤ :=
  NatTrans.commShift_iso_hom_of_localization (@DerivedCategory.Qh C _ _ h₁)
    (HomotopyCategory.subcategoryAcyclic C).trW ℤ (@DerivedCategory.Qh C _ _ h₂)
    (derivedEquivalence h₁ h₂).functor

/-- The isomorphism of the two localizations of the category of complexes commutes with the shift.
-/
instance commShift_modelCompQIso_hom : NatTrans.CommShift (modelCompQIso h₁ h₂).hom ℤ := by
  dsimp only [modelCompQIso, Iso.trans_hom, isoWhiskerRight_hom, isoWhiskerLeft_hom, Iso.symm_hom]
  infer_instance

/-- The inverse of the equivalence commutes with the shift. -/
instance modelEquivInverseCommShift : (derivedEquivalence h₁ h₂).inverse.CommShift ℤ :=
  (derivedEquivalence h₁ h₂).commShiftInverse ℤ

/-- The unit and the counit of the equivalence commute with the shift. -/
instance modelEquiv_commShift : (derivedEquivalence h₁ h₂).CommShift ℤ :=
  (derivedEquivalence h₁ h₂).commShift_of_functor ℤ

/-- The equivalence of two models is one of triangulated categories. -/
instance modelEquiv_isTriangulated :
    letI := shiftFunctor_additive h₁
    letI := shiftFunctor_additive h₂
    (derivedEquivalence h₁ h₂).IsTriangulated :=
  letI := shiftFunctor_additive h₁
  letI := shiftFunctor_additive h₂
  Equivalence.IsTriangulated.mk' _ (DCAG.Perfect.derivedEquivalence_isTriangulated h₁ h₂)

end TwoModels

section Grothendieck

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The shifts of the standard model are additive. -/
instance shiftFunctor_additive_standard (n : ℤ) :
    (shiftFunctor (@DerivedCategory C _ _ (HasDerivedCategory.standard C)) n).Additive :=
  shiftFunctor_additive _ n

variable (C) [IsGrothendieckAbelian.{w} C]

/-- The shifts of the locally small model are additive. -/
instance shiftFunctor_additive_grothendieck (n : ℤ) :
    (shiftFunctor (@DerivedCategory C _ _
      (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C)) n).Additive :=
  shiftFunctor_additive _ n

/-- The equivalences `DCAG.Injectives.grothendieckModelEquiv` and `DCAG.Perfect.derivedEquivalence`
are isomorphic functors. -/
def grothendieckModelEquivFunctorIso :
    (DCAG.Injectives.grothendieckModelEquiv.{w} C).functor ≅
      (derivedEquivalence (HasDerivedCategory.standard C)
        (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C)).functor :=
  letI : Localization.Lifting (@DerivedCategory.Q C _ _ (HasDerivedCategory.standard C))
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (@DerivedCategory.Q C _ _
        (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C))
      (derivedEquivalence (HasDerivedCategory.standard C)
        (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C)).functor :=
    ⟨modelCompQIso _ _⟩
  Localization.liftNatIso (@DerivedCategory.Q C _ _ (HasDerivedCategory.standard C))
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (@DerivedCategory.Q C _ _
      (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C))
    (@DerivedCategory.Q C _ _
      (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C)) _ _ (Iso.refl _)

end Grothendieck

end DCAG.DerivedModel

namespace SheafOfModules

open DCAG.DerivedModel

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})

/-- The shifts of the derived category of sheaves of modules are additive. -/
instance shiftFunctor_additive_derivedCategory (n : ℤ) :
    (shiftFunctor (DerivedCategory (SheafOfModules.{u} R)) n).Additive :=
  shiftFunctor_additive _ n

end SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

open DCAG.DerivedModel

variable (X : Scheme.{u})

/-- The shifts of the derived category of modules on a scheme are additive. -/
instance shiftFunctor_additive_derivedCategory (n : ℤ) :
    (shiftFunctor (DerivedCategory X.Modules) n).Additive :=
  shiftFunctor_additive _ n

/-- The equivalence of the standard derived category of `𝒪_X`-modules with the locally small one. It
is an abbreviation, since it is `DCAG.Perfect.derivedEquivalence`. -/
abbrev derivedModelEquiv :
    @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _) ≌ DerivedCategory X.Modules :=
  derivedEquivalence (HasDerivedCategory.standard _) (hasDerivedCategory X)

/-- The equivalence `derivedModelEquiv X` commutes with the localization functors. It is an
abbreviation, since it is `DCAG.DerivedModel.modelCompQIso`. -/
abbrev derivedModelEquivCompQIso :
    @DerivedCategory.Q X.Modules _ _ (HasDerivedCategory.standard _) ⋙
        (derivedModelEquiv X).functor ≅ DerivedCategory.Q :=
  modelCompQIso _ _

/-- The equivalences `DCAG.DerivedModel.schemeModulesComparison` and `derivedModelEquiv` are
isomorphic functors. -/
def schemeModulesComparisonFunctorIso :
    (schemeModulesComparison X).functor ≅ (derivedModelEquiv X).functor :=
  grothendieckModelEquivFunctorIso X.Modules

end AlgebraicGeometry.Scheme.Modules
