/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/DerivedStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardAnyModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DirectSums
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.QuasiCoherentAdjoint
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.Descent.QuasiCoherent.Effective

/-!
# A quasi-coherent module in degree zero

A quasi-coherent module in degree zero is an object of `D_QCoh(𝒪_X)`.

## Main definitions

* `DCAG.Duality.DerivedPushforward.derivedStructureSheaf`: the structure sheaf in degree zero.

## Main results

* `DCAG.Duality.DerivedPushforward.derivedCategoryB_singleFunctor_obj`: the statement above.

## Implementation notes

The derived categories are the locally small ones of
`Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`.

## References

* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
* [Stacks Project, Tag 0B6S](https://stacks.math.columbia.edu/tag/0B6S)
-/

-- The locally small derived categories of `𝒪_X`-modules.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe w u

namespace DCAG.Duality.DerivedPushforward

open DCAG.AlgebraicGeometry.QuasicoherentWeakSerre

variable {X : Scheme.{u}}

/-- A quasi-coherent module in degree zero has quasi-coherent cohomology. -/
theorem derivedCategoryB_singleFunctor_obj [HasDerivedCategory.{w} X.Modules] (M : X.Modules)
    (hM : M.IsQuasicoherent) :
    DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)
      ((DerivedCategory.singleFunctor X.Modules 0).obj M) := by
  refine DerivedCategoryB.derivedCategoryB_singleFunctor_obj (A := X.Modules) _ ?_ 0 hM
  exact isQuasicoherent_isWeakSerre X

/-- The structure sheaf in degree zero as an object of `D_QCoh(𝒪_X)`. -/
def derivedStructureSheaf (X : Scheme.{u}) : DCAG.Duality.quasiCoherentDerivedCategory X :=
  ⟨(DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf),
    derivedCategoryB_singleFunctor_obj _
      (inferInstance : (SheafOfModules.unit X.ringCatSheaf : X.Modules).IsQuasicoherent)⟩

end DCAG.Duality.DerivedPushforward

end
