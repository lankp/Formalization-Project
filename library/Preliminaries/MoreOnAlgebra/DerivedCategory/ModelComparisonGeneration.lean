/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/ModelComparisonGeneration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategoryModel
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparison
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonHomology
public import Preliminaries.MoreOnAlgebra.Perfect.CompactObjectAnyModel
public import Preliminaries.MoreOnAlgebra.Perfect.Regular

/-!
# Orthogonality to a complex and the comparison of derived categories

The equivalence `DCAG.Perfect.derivedEquivalence` between two choices of the derived category of an
abelian category preserves the statement that an object receives only zero morphisms from the shifts
of a complex.

## Main results

* `DCAG.DerivedModel.isZero_of_isZero_modelEquiv_functor_obj`: an object is zero if its image is.
* `DCAG.DerivedModel.forall_hom_shift_eq_zero_modelEquiv`: if all morphisms from the shifts of a
  complex to an object are zero, then so are those to its image.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Perfect (derivedEquivalence)

universe u v w z

namespace DCAG.DerivedModel

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An object is zero if its image under the equivalence of two derived categories is. -/
theorem isZero_of_isZero_modelEquiv_functor_obj (h₁ : HasDerivedCategory.{w} C)
    (h₂ : HasDerivedCategory.{z} C) (E : @DerivedCategory C _ _ h₁)
    (h : IsZero ((derivedEquivalence h₁ h₂).functor.obj E)) : IsZero E :=
  IsZero.of_iso ((derivedEquivalence h₁ h₂).inverse.map_isZero h)
      ((derivedEquivalence h₁ h₂).unitIso.app E)

/-- The shifts of a complex in the two derived categories correspond to each other. -/
def modelEquivQShiftIso (h₁ : HasDerivedCategory.{w} C) (h₂ : HasDerivedCategory.{z} C)
    (K : CochainComplex C ℤ) (n : ℤ) :
    letI := h₂
    ((DerivedCategory.Q).obj K)⟦n⟧ ≅
      (derivedEquivalence h₁ h₂).functor.obj (letI := h₁; ((DerivedCategory.Q).obj K)⟦n⟧) :=
  letI := h₂
  ((DerivedCategory.Q.commShiftIso n).app K).symm ≪≫
    ((modelCompQIso h₁ h₂).app (K⟦n⟧)).symm ≪≫
    (derivedEquivalence h₁ h₂).functor.mapIso (letI := h₁; (DerivedCategory.Q.commShiftIso n).app K)

/-- If all morphisms from the shifts of a complex `K` to an object `E` are zero, then so are those
from the shifts of `K` to the image of `E` in the other derived category. -/
theorem forall_hom_shift_eq_zero_modelEquiv (h₁ : HasDerivedCategory.{w} C)
    (h₂ : HasDerivedCategory.{z} C) (K : CochainComplex C ℤ) (E : @DerivedCategory C _ _ h₁)
    (h : letI := h₁; ∀ (n : ℤ) (g : ((DerivedCategory.Q).obj K)⟦n⟧ ⟶ E), g = 0) :
    letI := h₂
    ∀ (n : ℤ) (g : ((DerivedCategory.Q).obj K)⟦n⟧ ⟶ (derivedEquivalence h₁ h₂).functor.obj E),
      g = 0 := by
  intro n g
  have hpre := h n ((derivedEquivalence h₁ h₂).fullyFaithfulFunctor.preimage
    ((modelEquivQShiftIso h₁ h₂ K n).inv ≫ g))
  have hz : (modelEquivQShiftIso h₁ h₂ K n).inv ≫ g = 0 := by
    have := congrArg (derivedEquivalence h₁ h₂).functor.map hpre
    rw [Functor.FullyFaithful.map_preimage] at this
    rw [this]
    have : (derivedEquivalence h₁ h₂).functor.PreservesZeroMorphisms := by
      have := modelEquiv_functor_additive h₁ h₂
      infer_instance
    exact Functor.map_zero _ _ _
  rw [← cancel_epi (modelEquivQShiftIso h₁ h₂ K n).inv, hz, comp_zero]

end DCAG.DerivedModel
