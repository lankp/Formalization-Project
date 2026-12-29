/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionCommShift
public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedCounitComplex
public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedExtensionScalars

/-!
# The derived extension and restriction of scalars as an adjunction, and shifts

For a homomorphism `f : A → B` of commutative rings, the adjunction between the derived extension
of scalars `D(A) ⥤ D(B)` and the restriction of scalars commutes with the shifts.  This is
AxiomMath's `CategoryTheory.Adjunction.commShift_of_isLeftDerivedFunctor`.
-/

@[expose] public section

open CategoryTheory
open RingTheory.TorIndependence (totalDerivedExtensionScalarsAdjunction)

universe u

noncomputable section

namespace CochainComplex.DerivedExtensionScalars

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)

/-- The termwise adjunction between extension and restriction of scalars of complexes commutes with
the shifts. -/
instance instCommShiftMapHomologicalComplexExtendRestrict :
    ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).CommShift ℤ := by
  refine Adjunction.CommShift.mk' _ _ ⟨fun a ↦ ?_⟩
  ext K n
  simp [Adjunction.mapHomologicalComplex, Functor.commShiftIso_comp_hom_app]

/-- The adjunction between derived extension and restriction of scalars commutes with the shifts. -/
instance instCommShiftTotalDerivedExtensionScalarsAdjunction :
    (totalDerivedExtensionScalarsAdjunction f).CommShift ℤ :=
  let c : DerivedCategory.Q ⋙ (totalDerivedExtensionScalars.{u, u, u} f).functor ⟶
      (ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q := (totalDerivedExtensionScalars.{u, u, u} f).comparison
  haveI : (totalDerivedExtensionScalars.{u, u, u} f).functor.IsLeftDerivedFunctor c
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)) :=
    (totalDerivedExtensionScalars.{u, u, u} f).isLeftDerived
  Adjunction.commShift_of_isLeftDerivedFunctor
    ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ))
    (totalDerivedExtensionScalarsAdjunction f) c
    (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryFactors.inv
    (totalDerivedExtensionScalarsAdjunction_unit_app_Q f) ℤ
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))
    (instCommShiftExtendScalarsComparison f)

end CochainComplex.DerivedExtensionScalars
