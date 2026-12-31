/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp

/-!
# The comparison of derived with termwise extension of scalars

For a homomorphism `f : A → B` of commutative rings, AxiomMath's
`CochainComplex.DerivedExtensionScalars.extendScalarsComparison` is the canonical morphism from the
derived extension of scalars `B ⊗ᴸ_A M` to the termwise extension of scalars of a complex `M`
(Stacks 06Y5).  It commutes with the shifts, and it is an isomorphism when `M` is K-flat.

## Main results

* `CochainComplex.DerivedExtensionScalars.isIso_extendScalarsComparison_app`: the comparison is an
  isomorphism on K-flat complexes.

## References

* [Stacks, Tag 06Y5]
-/

@[expose] public section

open CategoryTheory

universe u

namespace CochainComplex.DerivedExtensionScalars

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)

/-- The comparison of derived with termwise extension of scalars commutes with the shifts. -/
instance instCommShiftExtendScalarsComparison :
    NatTrans.CommShift (extendScalarsComparison f) ℤ where
  shift_comm n := by
    ext X
    have h := NatTrans.shift_app_comm (totalDerivedExtensionScalars.{u, u, u} f).comparison n X
    rw [extensionOfScalarsComplexGeneral_commShiftIso_hom_app, Functor.commShiftIso_comp_hom_app,
      Category.assoc] at h
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_comp_hom_app, Category.assoc]
    exact h

/-- On a K-flat complex, derived extension of scalars is termwise extension of scalars. -/
lemma isIso_extendScalarsComparison_app (M : CochainComplex (ModuleCat.{u} A) ℤ) (hM : M.KFlat) :
    IsIso ((extendScalarsComparison f).app M) :=
  (totalDerivedExtensionScalars.{u, u, u} f).comparison_isIso_of_kFlat M hM

end CochainComplex.DerivedExtensionScalars
