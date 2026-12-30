/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Bridge/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategoryModel
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModelShiftedHom
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModelTargetIso
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparison
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonExactFunctor
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonQuotient

/-!
# The comparison between two models of the derived category

`HasDerivedCategory.{w} C` is the *choice* of a localization of `CochainComplex C ℤ` at the
quasi-isomorphisms, with morphisms in `Type w`. Two choices `h₁ h₂` give two categories
`@DerivedCategory C _ _ h₁` and `@DerivedCategory C _ _ h₂`, compared by the equivalence
`DCAG.Perfect.derivedEquivalence h₁ h₂` coming from the uniqueness of localizations. This
file shows that this comparison is a triangulated equivalence, that it reflects isomorphisms and
zero objects in both directions, and compares it with the shrinking comparison of a Grothendieck
abelian category. For sheaves of modules it specializes the comparison to the standard model
`HasDerivedCategory.standard` and the locally small models `SheafOfModules.hasDerivedCategory`
and `AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`.

## Main definitions

* `DCAG.DerivedModel.grothendieckModelEquivFunctorIso`: the shrinking comparison
  `DCAG.Injectives.grothendieckModelEquiv` and `modelEquiv` are isomorphic functors.
* `SheafOfModules.derivedModelEquiv`, `AlgebraicGeometry.Scheme.Modules.derivedModelEquiv`: the
  comparisons of the standard model with the locally small one, and their
  `derivedModelEquivCompQIso` with the localization functors.
* `AlgebraicGeometry.Scheme.Modules.schemeModulesComparisonFunctorIso`: the shrinking comparison
  for `X.Modules` is isomorphic to `derivedModelEquiv X`.

## Main results

* Instances: `(modelEquiv h₁ h₂).functor.CommShift ℤ`, `modelEquivInverseCommShift`,
  `modelEquiv_commShift`, `modelEquiv_isTriangulated`, and `commShift_modelCompQIso_hom`,
  `commShift_compUniqFunctor_Qh_hom`: the identifications with `Q` and `Qh` commute with the shift.
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory Category Functor Limits
open DCAG.Perfect (derivedEquivalence)

universe u v w z

namespace DCAG.DerivedModel

section OneModel

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The shift functors of any chosen derived category are additive. -/
theorem shiftFunctor_additive (h : HasDerivedCategory.{w} C) (n : ℤ) :
    (shiftFunctor (@DerivedCategory C _ _ h) n).Additive := by
  let := h
  infer_instance

end OneModel

section TwoModels

variable {C : Type u} [Category.{v} C] [Abelian C]
  (h₁ : HasDerivedCategory.{w} C) (h₂ : HasDerivedCategory.{z} C)

attribute [instance] DCAG.Perfect.derivedEquivalenceCommShift

/-- The comparison of the two localizations of the homotopy category commutes with the shift. -/
instance commShift_compUniqFunctor_Qh_hom :
    NatTrans.CommShift (Localization.compUniqFunctor (@DerivedCategory.Qh C _ _ h₁)
      (@DerivedCategory.Qh C _ _ h₂) (HomotopyCategory.subcategoryAcyclic C).trW).hom ℤ :=
  NatTrans.commShift_iso_hom_of_localization (@DerivedCategory.Qh C _ _ h₁)
    (HomotopyCategory.subcategoryAcyclic C).trW ℤ (@DerivedCategory.Qh C _ _ h₂)
    (derivedEquivalence h₁ h₂).functor

/-- The comparison of the two localizations of cochain complexes commutes with the shift. -/
instance commShift_modelCompQIso_hom : NatTrans.CommShift (modelCompQIso h₁ h₂).hom ℤ := by
  dsimp only [modelCompQIso, Iso.trans_hom, isoWhiskerRight_hom, isoWhiskerLeft_hom, Iso.symm_hom]
  infer_instance

/-- The inverse of the comparison equivalence commutes with the shift. -/
instance modelEquivInverseCommShift : (derivedEquivalence h₁ h₂).inverse.CommShift ℤ :=
  (derivedEquivalence h₁ h₂).commShiftInverse ℤ

/-- The comparison equivalence is compatible with the shift: its unit and counit commute with
the shift. -/
instance modelEquiv_commShift : (derivedEquivalence h₁ h₂).CommShift ℤ :=
  (derivedEquivalence h₁ h₂).commShift_of_functor ℤ

/-- The comparison equivalence is a triangulated equivalence. -/
instance modelEquiv_isTriangulated :
    letI := shiftFunctor_additive h₁
    letI := shiftFunctor_additive h₂
    (derivedEquivalence h₁ h₂).IsTriangulated :=
  letI := shiftFunctor_additive h₁
  letI := shiftFunctor_additive h₂
  Equivalence.IsTriangulated.mk' _ (DCAG.Perfect.derivedEquivalence_isTriangulated h₁ h₂)

end TwoModels

/-! ### The standard model and the model of a Grothendieck abelian category -/

section Grothendieck

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The shift functors of the standard model are additive. -/
instance shiftFunctor_additive_standard (n : ℤ) :
    (shiftFunctor (@DerivedCategory C _ _ (HasDerivedCategory.standard C)) n).Additive :=
  shiftFunctor_additive _ n

variable (C) [IsGrothendieckAbelian.{w} C]

/-- The shift functors of the derived category model
`DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian` of a Grothendieck abelian category
are additive. -/
instance shiftFunctor_additive_grothendieck (n : ℤ) :
    (shiftFunctor (@DerivedCategory C _ _
      (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{w} C)) n).Additive :=
  shiftFunctor_additive _ n

/-- **The two comparisons of the standard model with the model of a Grothendieck abelian category
agree.** The shrinking equivalence `DCAG.Injectives.grothendieckModelEquiv` and the comparison
`modelEquiv` given by the uniqueness of localizations are isomorphic functors: both lift the
localization functor of `DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian` along the
standard one. -/
def grothendieckModelEquivFunctorIso :
    (DCAG.Injectives.grothendieckModelEquiv.{w} C).functor ≅
      (derivedEquivalence (HasDerivedCategory.standard C)
        (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{w} C)).functor :=
  letI : Localization.Lifting (@DerivedCategory.Q C _ _ (HasDerivedCategory.standard C))
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (@DerivedCategory.Q C _ _
        (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{w} C))
      (derivedEquivalence (HasDerivedCategory.standard C)
        (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{w} C)).functor :=
    ⟨modelCompQIso _ _⟩
  Localization.liftNatIso (@DerivedCategory.Q C _ _ (HasDerivedCategory.standard C))
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (@DerivedCategory.Q C _ _
      (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{w} C))
    (@DerivedCategory.Q C _ _
      (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{w} C)) _ _ (Iso.refl _)

end Grothendieck

end DCAG.DerivedModel

/-! ### Sheaves of modules -/

namespace SheafOfModules

open DCAG.DerivedModel

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})

/-- The shift functors of the locally small derived category of sheaves of `R`-modules are
additive. -/
instance shiftFunctor_additive_derivedCategory (n : ℤ) :
    (shiftFunctor (DerivedCategory (SheafOfModules.{u} R)) n).Additive :=
  shiftFunctor_additive _ n

end SheafOfModules

/-! ### Sheaves of modules on a scheme -/

namespace AlgebraicGeometry.Scheme.Modules

open DCAG.DerivedModel

variable (X : Scheme.{u})

/-- The shift functors of the locally small derived category of `𝒪_X`-modules are additive. -/
instance shiftFunctor_additive_derivedCategory (n : ℤ) :
    (shiftFunctor (DerivedCategory X.Modules) n).Additive :=
  shiftFunctor_additive _ n

/-- The comparison of the standard derived category of `𝒪_X`-modules with the locally small one
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`. -/
abbrev derivedModelEquiv :
    @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _) ≌ DerivedCategory X.Modules :=
  derivedEquivalence (HasDerivedCategory.standard _) (hasDerivedCategory X)

/-- The comparison of the two derived categories of `𝒪_X`-modules identifies their localization
functors. -/
abbrev derivedModelEquivCompQIso :
    @DerivedCategory.Q X.Modules _ _ (HasDerivedCategory.standard _) ⋙
        (derivedModelEquiv X).functor ≅ DerivedCategory.Q :=
  modelCompQIso _ _

/-- The shrinking comparison `DCAG.DerivedModel.schemeModulesComparison` and
`derivedModelEquiv` are isomorphic functors. -/
def schemeModulesComparisonFunctorIso :
    (schemeModulesComparison X).functor ≅ (derivedModelEquiv X).functor :=
  grothendieckModelEquivFunctorIso X.Modules

end AlgebraicGeometry.Scheme.Modules

end
