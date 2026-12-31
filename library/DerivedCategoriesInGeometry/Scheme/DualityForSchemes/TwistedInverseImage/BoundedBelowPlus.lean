/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/BoundedBelowPlus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UniformBoundAnyModel
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointBoundedBelow

/-!
# The bounded below quasi-coherent derived category

## Main definitions

* `DCAG.Duality.quasiCoherentDerivedCategoryPlusOfModel`: the category `D⁺_QCoh(𝒪_Z)` of a scheme.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe w u

namespace DCAG.Duality

/-- **The category `D⁺_QCoh(𝒪_Z)`** of a scheme `Z`: the full subcategory of `D_QCoh(𝒪_Z)` of
objects with bounded below cohomology. -/
abbrev quasiCoherentDerivedCategoryPlusOfModel (Z : Scheme.{u}) [HasDerivedCategory.{w} Z.Modules] :
    Type (u + 1) :=
  ObjectProperty.FullSubcategory
    (fun K : quasiCoherentDerivedCategory Z ↦ DerivedCategoryB.IsBoundedBelow K.obj)



end DCAG.Duality

end
