/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import SchemeTheory.PropertiesOfSchemes.Regular
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RegularShiftedInvertible
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexModelIndependence
import SchemeTheory.ResolutionOfSurfaces.Duality.ExceptionalDualizingSheafIdentification

/-!
# Dualizing complexes on connected regular schemes

A dualizing complex on a connected regular scheme is a shifted invertible module, in any model of
the derived category.

## Main results

* `DCAG.Duality.IsDualizingComplex.exists_isInvertible_iso_shift`: a dualizing complex on a
  connected regular scheme is isomorphic to `L[a]` for an invertible module `L` and an integer `a`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0AWX, 0BFQ and 0FPG.

## Tags

dualizing complex, regular scheme, invertible module
-/

public section

open AlgebraicGeometry CategoryTheory DCAG.DerivedModel

universe w u

namespace DCAG.Duality

/-- A dualizing complex on a connected regular scheme, in any model of the derived category, is
isomorphic to `L[a]` for an invertible module `L` and an integer `a`. -/
theorem IsDualizingComplex.exists_isInvertible_iso_shift {X : Scheme.{u}} [IsLocallyNoetherian X]
    [ConnectedSpace X] [h : HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    (hK : IsDualizingComplex K) (hX : IsRegular X) :
    ∃ (L : X.Modules) (a : ℤ), DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      L ∧
      Nonempty (K ≅ ((DerivedCategory.singleFunctor X.Modules 0).obj L)⟦a⟧) := by
  let h' := HasDerivedCategory.standard X.Modules
  obtain ⟨m, L, hL, ⟨e⟩⟩ := @IsDualizingComplex.exists_isInvertible_iso_singleFunctor X _ _ _
    ((isDualizingComplex_modelEquiv_iff h h' K).2 hK) hX
  exact ⟨L, -m, hL, ⟨(Perfect.derivedEquivalence h h').functor.preimageIso
    (e ≪≫ ((modelSingleFunctorIso h h' m).app L).symm) ≪≫
      (((@DerivedCategory.singleFunctors _ _ _ h).shiftIso (-m) m 0
        (neg_add_cancel m)).app L).symm⟩⟩

end DCAG.Duality
