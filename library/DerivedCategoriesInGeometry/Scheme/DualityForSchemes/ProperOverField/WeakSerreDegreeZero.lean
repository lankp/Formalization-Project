/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProperOverField/CoherentTracePairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# Objects of a weak Serre subcategory in degree zero

## Main results

* `DerivedCategoryB.derivedCategoryBBounded_singleFunctor_obj`: an object of a weak Serre
  subcategory `B`, placed in degree zero, lies in `D^b_B`.
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe v w u

namespace DerivedCategoryB

open DerivedCategory WeakSerre

variable {A : Type w} [Category.{v} A] [Abelian A] [HasDerivedCategory A]

/-- An object of a weak Serre subcategory `B`, placed in degree zero, lies in `D^b_B`. -/
theorem derivedCategoryBBounded_singleFunctor_obj (B : ObjectProperty A) (hB : IsWeakSerre B)
    (M : A) (hM : B M) :
    derivedCategoryBBounded B ((singleFunctor A 0).obj M) :=
  have h := derivedCategoryBPlus_singleFunctor_obj B hB M hM
  ⟨⟨h.1, 0, fun n hn ↦ isZero_of_isLE _ 0 n hn⟩, h.2⟩

end DerivedCategoryB
