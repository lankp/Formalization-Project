/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/ModelComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelEquivalence
public import Preliminaries.MoreOnAlgebra.Perfect.Characterizing
public import Preliminaries.MoreOnAlgebra.Perfect.FibreCriterion.FibreCohomologyVanishing
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext

/-!
# The comparison of two derived categories of an abelian category

The derived category of an abelian category depends on the choice of a localization. The equivalence
`DCAG.Perfect.derivedEquivalence` compares two choices. Here it is related to the localization
functors on complexes.

## Main definitions

* `DCAG.DerivedModel.modelCompQIso`: the equivalence commutes with the localization functors.
* `DCAG.DerivedModel.modelInverseCompQIso`: its inverse commutes with the localization functors.

## Main results

* `DCAG.DerivedModel.modelEquiv_functor_additive`: the equivalence is additive.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open DCAG.Perfect (derivedEquivalence)

universe u v w z

namespace DCAG.DerivedModel

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The equivalence of two derived categories commutes with the localization functors. -/
def modelCompQIso (h₁ : HasDerivedCategory.{w} C) (h₂ : HasDerivedCategory.{z} C) :
    @DerivedCategory.Q C _ _ h₁ ⋙ (derivedEquivalence h₁ h₂).functor ≅
      @DerivedCategory.Q C _ _ h₂ :=
  Functor.isoWhiskerRight (@DerivedCategory.quotientCompQhIso C _ _ h₁).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Localization.compUniqFunctor _ _ _) ≪≫
    @DerivedCategory.quotientCompQhIso C _ _ h₂

/-- The inverse of the equivalence of two derived categories commutes with the localization
functors. -/
def modelInverseCompQIso (h₁ : HasDerivedCategory.{w} C) (h₂ : HasDerivedCategory.{z} C) :
    @DerivedCategory.Q C _ _ h₂ ⋙ (derivedEquivalence h₁ h₂).inverse ≅
      @DerivedCategory.Q C _ _ h₁ :=
  Functor.isoWhiskerRight (modelCompQIso h₁ h₂).symm (derivedEquivalence h₁ h₂).inverse ≪≫
    Functor.isoWhiskerLeft (@DerivedCategory.Q C _ _ h₁) (derivedEquivalence h₁ h₂).unitIso.symm ≪≫
    (@DerivedCategory.Q C _ _ h₁).rightUnitor

/-- The equivalence of two derived categories is additive. -/
theorem modelEquiv_functor_additive (h₁ : HasDerivedCategory.{w} C)
    (h₂ : HasDerivedCategory.{z} C) : (derivedEquivalence h₁ h₂).functor.Additive := by
  let := h₁
  let := h₂
  rw [Localization.functor_additive_iff (@DerivedCategory.Qh C _ _ h₁)
    (HomotopyCategory.subcategoryAcyclic C).trW]
  exact Functor.additive_of_iso (Localization.compUniqFunctor _ _ _).symm

end DCAG.DerivedModel
