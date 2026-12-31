/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/Ext/SquareZeroExtensionDerivedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomFinite
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDualityRing.Ext
public import Preliminaries.DerivedCategories.Elementary

/-!
# The cohomology of a complex in degree zero

## Main results

* `DCAG.SquareZeroExt.isZero_homology_singleFunctor`: `M[0]` has no cohomology in degrees `q ≠ 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w

namespace DCAG.SquareZeroExt

section General

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The cohomology of `M[0]` vanishes in every degree `q ≠ 0`. -/
theorem isZero_homology_singleFunctor (M : C) {q : ℤ} (hq : q ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor C q).obj
      ((DerivedCategory.singleFunctor C 0).obj M)) := by
  rcases lt_or_gt_of_ne hq with hq | hq
  · exact DerivedCategory.isZero_of_isGE _ 0 q hq
  · exact DerivedCategory.isZero_of_isLE _ 0 q hq

end General

end DCAG.SquareZeroExt

end
