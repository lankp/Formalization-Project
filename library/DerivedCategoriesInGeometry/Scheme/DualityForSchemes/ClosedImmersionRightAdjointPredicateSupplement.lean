/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ClosedImmersionRightAdjointPredicateSupplement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerived
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportQuasicoherentAnyModel
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.ClosedQuotient

/-!
# `D⁺_QCoh` and the conclusion of [Stacks, Tag 0A9X]

The bounded-below part `D⁺_QCoh(𝒪_Z)` of the quasi-coherent derived category of a scheme, and,
for a closed immersion `i : Z ⟶ W`, the property of a candidate right adjoint of `Ri_*` that it
agrees on `D⁺_QCoh(𝒪_W)` with `R𝓗om_{𝒪_W}(𝒪_Z, -)`, both at a given model of the derived category.

## Main definitions

* `DCAG.Duality.isBoundedBelowQuasiCoherentAtModel`: the bounded-below objects of `D_QCoh(𝒪_Z)`.
* `DCAG.Duality.quasiCoherentDerivedCategoryPlusAtModel`: the category `D⁺_QCoh(𝒪_Z)`.

## References

* [Stacks Project, Tag 0A9X](https://stacks.math.columbia.edu/tag/0A9X)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory RingedSpaceModuleAdjunction

universe w u

namespace DCAG.Duality

attribute [local instance] HasDerivedCategory.standard in
/-- The bounded-below objects of `D_QCoh(𝒪_Z)`, as a property of its objects. -/
abbrev isBoundedBelowQuasiCoherentAtModel (Z : Scheme.{u}) [HasDerivedCategory.{w} Z.Modules] :
    ObjectProperty (quasiCoherentDerivedCategory Z) :=
  fun K => DerivedCategoryB.IsBoundedBelow K.obj

/-- `D⁺_QCoh(𝒪_Z)`: the bounded-below objects of the quasi-coherent derived category of a
scheme, as a category, at the model of the derived category given by the instance parameter. -/
abbrev quasiCoherentDerivedCategoryPlusAtModel (Z : Scheme.{u}) [HasDerivedCategory.{w} Z.Modules] :
    Type (u + 1) :=
  ObjectProperty.FullSubcategory (isBoundedBelowQuasiCoherentAtModel Z)

end DCAG.Duality

end
