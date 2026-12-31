/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ClosedImmersionRightAdjointPredicateSupplement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportQuasicoherentAnyModel
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange

/-!
# Bounded below complexes with quasi-coherent cohomology

The full subcategory `D⁺_QCoh(𝒪_Z)` of `D_QCoh(𝒪_Z)`, at any model of the derived category of
`𝒪_Z`-modules.

## Main definitions

* `DCAG.Duality.isBoundedBelowQuasiCoherentAtModel`: the bounded below objects of `D_QCoh(𝒪_Z)`.
* `DCAG.Duality.quasiCoherentDerivedCategoryPlusAtModel`: the category `D⁺_QCoh(𝒪_Z)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe w u

namespace DCAG.Duality

attribute [local instance] HasDerivedCategory.standard in
/-- The bounded-below objects of `D_QCoh(𝒪_Z)`, as a property of its objects. -/
abbrev isBoundedBelowQuasiCoherentAtModel (Z : Scheme.{u}) [HasDerivedCategory.{w} Z.Modules] :
    ObjectProperty (quasiCoherentDerivedCategory Z) :=
  fun K ↦ DerivedCategoryB.IsBoundedBelow K.obj

/-- The category `D⁺_QCoh(𝒪_Z)` of the bounded below objects of `D_QCoh(𝒪_Z)`. -/
abbrev quasiCoherentDerivedCategoryPlusAtModel (Z : Scheme.{u}) [HasDerivedCategory.{w} Z.Modules] :
    Type (u + 1) :=
  ObjectProperty.FullSubcategory (isBoundedBelowQuasiCoherentAtModel Z)

end DCAG.Duality
