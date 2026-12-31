/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/Characterizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Shift.Localization
public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# The equivalence of two models of the derived category

`HasDerivedCategory.{w} C` chooses a localization of the complexes of `C` at the quasi-isomorphisms.
Two choices give equivalent triangulated categories.

## Main definitions

* `DCAG.Perfect.derivedEquivalence`: the equivalence.
* `DCAG.Perfect.derivedEquivalenceCommShift`: it commutes with the shift.
* `DCAG.Perfect.derivedEquivalenceCompQIso`: it is compatible with the functors from complexes.

## Main results

* `DCAG.Perfect.derivedEquivalence_isTriangulated`: the equivalence is triangulated.
-/

@[expose] public section

open CategoryTheory

universe u v w z

namespace DCAG.Perfect

variable {C : Type u} [Category.{v} C] [Abelian C]
  (h₁ : HasDerivedCategory.{w} C) (h₂ : HasDerivedCategory.{z} C)

/-- The equivalence of the two derived categories of `C`: both are the localization of the homotopy
category at the acyclic complexes.  An abbreviation, so that the lemmas on
`CategoryTheory.Localization.uniq` apply. -/
noncomputable abbrev derivedEquivalence :=
  Localization.uniq (@DerivedCategory.Qh C _ _ h₁) (@DerivedCategory.Qh C _ _ h₂)
    (HomotopyCategory.subcategoryAcyclic C).trW

/-- The equivalence commutes with the shift. -/
@[instance_reducible]
noncomputable def derivedEquivalenceCommShift :
    (derivedEquivalence h₁ h₂).functor.CommShift ℤ :=
  Functor.commShiftOfLocalization (@DerivedCategory.Qh C _ _ h₁)
    (HomotopyCategory.subcategoryAcyclic C).trW ℤ (@DerivedCategory.Qh C _ _ h₂)
    (derivedEquivalence h₁ h₂).functor

attribute [local instance] derivedEquivalenceCommShift

/-- The equivalence is triangulated. -/
theorem derivedEquivalence_isTriangulated :
    letI : ∀ n : ℤ, (shiftFunctor (@DerivedCategory C _ _ h₁) n).Additive :=
      by let := h₁; infer_instance
    letI : ∀ n : ℤ, (shiftFunctor (@DerivedCategory C _ _ h₂) n).Additive :=
      by let := h₂; infer_instance
    (derivedEquivalence h₁ h₂).functor.IsTriangulated := by
  have : ∀ n : ℤ, (shiftFunctor (@DerivedCategory C _ _ h₁) n).Additive := by
    let := h₁
    infer_instance
  have : ∀ n : ℤ, (shiftFunctor (@DerivedCategory C _ _ h₂) n).Additive := by
    let := h₂
    infer_instance
  exact Functor.isTriangulated_of_precomp_iso
    (Localization.Lifting.iso (@DerivedCategory.Qh C _ _ h₁)
      (HomotopyCategory.subcategoryAcyclic C).trW (@DerivedCategory.Qh C _ _ h₂)
      (derivedEquivalence h₁ h₂).functor)

/-- The equivalence is compatible with the functors from the complexes of `C`. -/
noncomputable def derivedEquivalenceCompQIso :
    @DerivedCategory.Q C _ _ h₁ ⋙ (derivedEquivalence h₁ h₂).functor ≅
      @DerivedCategory.Q C _ _ h₂ :=
  Functor.isoWhiskerRight (@DerivedCategory.quotientCompQhIso C _ _ h₁).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Localization.compUniqFunctor _ _ _) ≪≫
    @DerivedCategory.quotientCompQhIso C _ _ h₂

end DCAG.Perfect
