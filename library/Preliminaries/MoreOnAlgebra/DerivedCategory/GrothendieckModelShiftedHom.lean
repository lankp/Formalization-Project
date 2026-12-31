/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/GrothendieckModelShiftedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CohomologyPresheafLocallyZero
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom

/-!
# The comparison of two models of the derived category and the shift

For a Grothendieck abelian category the equivalence `DCAG.Injectives.grothendieckModelEquiv` of the
standard model of the derived category with the locally small one is additive and commutes with the
shift.

## Main definitions

* `DCAG.Injectives.grothendieckModelEquivCommShift`: the commutation with the shift.

## Main results

* `DCAG.Injectives.grothendieckModelEquiv_functor_additive`: the equivalence is additive.

## References

* [Stacks Project, Tag 079Q](https://stacks.math.columbia.edu/tag/079Q)
* [Stacks Project, Tag 06XQ](https://stacks.math.columbia.edu/tag/06XQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

universe w v u

namespace DCAG.Injectives

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- The equivalence of the two models extends the localization functor of the locally small one. -/
instance grothendieckModelEquiv_lifting :
    Localization.Lifting (@DerivedCategory.Q C _ _ (HasDerivedCategory.standard C))
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (@DerivedCategory.Q C _ _ (hasDerivedCategoryOfIsGrothendieckAbelian.{w} C))
      (grothendieckModelEquiv.{w} C).functor :=
  ⟨Iso.refl _⟩

/-- The equivalence of the two models commutes with the shift. -/
@[instance_reducible]
def grothendieckModelEquivCommShift : (grothendieckModelEquiv.{w} C).functor.CommShift ℤ :=
  Functor.commShiftOfLocalization (@DerivedCategory.Q C _ _ (HasDerivedCategory.standard C))
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) ℤ
    (@DerivedCategory.Q C _ _ (hasDerivedCategoryOfIsGrothendieckAbelian.{w} C))
    (grothendieckModelEquiv.{w} C).functor

attribute [local instance] grothendieckModelEquivCommShift

/-- The equivalence of the two models is additive. -/
theorem grothendieckModelEquiv_functor_additive :
    (grothendieckModelEquiv.{w} C).functor.Additive := by
  let := HasDerivedCategory.standard C
  rw [Localization.functor_additive_iff (@DerivedCategory.Qh C _ _ (HasDerivedCategory.standard C))
    (HomotopyCategory.subcategoryAcyclic C).trW]
  let := hasDerivedCategoryOfIsGrothendieckAbelian.{w} C
  exact Functor.additive_of_iso (DCAG.DerivedModel.shrinkComparisonQhIso C)

end DCAG.Injectives
