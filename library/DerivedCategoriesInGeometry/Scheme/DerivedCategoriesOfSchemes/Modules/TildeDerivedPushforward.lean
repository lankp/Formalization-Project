/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.TildeDerivedTensor
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.Functors.RightDerivedSquare
public import Preliminaries.DerivedCategories.QuasiCoherent.Coherator.AffinePushforwardLeray
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# The derived direct image between affine schemes

Let `φ : A ⟶ B` be a homomorphism of commutative rings.  For `X` in `D(B)`, the derived direct
image of `X~` along `Spec φ` is the associated complex of sheaves of the restriction of `X` along
`φ`, naturally in `X` and compatibly with the shifts.  AxiomMath has this for the restriction of
the derived direct image to complexes with quasi-coherent cohomology
(`AlgebraicGeometry.derivedTildeCompDerivedQuasicoherentPushforwardIso`, Stacks 0DJK), at another
model of the derived categories and without the shifts.

## Main definitions

* `AlgebraicGeometry.specDerivedPushforward`: the derived direct image along `Spec φ`.
* `AlgebraicGeometry.tildeDerivedPushforwardIso`: the isomorphism.

## References

* [Stacks Project, Tag 0DJK](https://stacks.math.columbia.edu/tag/0DJK)
* [Stacks Project, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward derivedPushforwardUnit)

universe u

noncomputable section

namespace AlgebraicGeometry

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {A B : CommRingCat.{u}} (φ : A ⟶ B)

/-- The direct image of modules along `Spec φ`. An abbreviation, so that AxiomMath's results on it
apply. -/
abbrev specPushforward : SpecModules B ⥤ SpecModules A :=
  modulePushforward (Spec.map φ).toLRSHom.toShHom

instance : (specPushforward φ).Additive :=
  inferInstanceAs (modulePushforward (Spec.map φ).toLRSHom.toShHom).Additive

/-- The derived direct image along `Spec φ`, the right derived functor of the direct image
(AxiomMath, `DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward`). An
abbreviation, so that AxiomMath's results on it apply. -/
abbrev specDerivedPushforward : DerivedCategory (SpecModules B) ⥤ DerivedCategory (SpecModules A) :=
  derivedPushforward (Spec.map φ).toLRSHom.toShHom

/-- The canonical morphism from the direct image of a complex to its derived direct image. -/
def specDerivedPushforwardUnit :
    (specPushforward φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ specDerivedPushforward φ :=
  derivedPushforwardUnit (Spec.map φ).toLRSHom.toShHom

instance : (specDerivedPushforward φ).IsRightDerivedFunctor (specDerivedPushforwardUnit φ)
    (HomotopyCategory.quasiIso (SpecModules B) (ComplexShape.up ℤ)) :=
  inferInstanceAs ((derivedPushforward (Spec.map φ).toLRSHom.toShHom).IsRightDerivedFunctor
    (derivedPushforwardUnit (Spec.map φ).toLRSHom.toShHom)
      (HomotopyCategory.quasiIso (SheafOfModules.{u}
        (structureSheafRing (Spec B).toRingedSpace)) (ComplexShape.up ℤ)))

/-- The derived direct image commutes with the shifts, as a right derived functor. -/
instance : (specDerivedPushforward φ).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift _ (specDerivedPushforwardUnit φ)
    (HomotopyCategory.quasiIso (SpecModules B) (ComplexShape.up ℤ)) ℤ

instance : NatTrans.CommShift (specDerivedPushforwardUnit φ) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift _ (specDerivedPushforwardUnit φ)
    (HomotopyCategory.quasiIso (SpecModules B) (ComplexShape.up ℤ)) ℤ

private lemma isIso_specDerivedPushforwardUnit_app (K : CochainComplex (ModuleCat.{u} B) ℤ) :
    IsIso ((specDerivedPushforwardUnit φ).app
      ((HomotopyCategory.quotient (SpecModules B) (ComplexShape.up ℤ)).obj
        ((specTildeComplex B).obj K))) :=
  isIso_derivedPushforwardUnit_app_of_isAffineHom (Spec.map φ) ((specTildeComplex B).obj K)
    fun n ↦ inferInstanceAs ((tilde.functor B).obj (K.X n)).IsQuasicoherent

/-- The direct image of `N~` along `Spec φ` is the associated sheaf of the restriction of `N`
along `φ` (AxiomMath, `pushforwardTildeIso`, Stacks 01I9). -/
def specTildePushforwardIso :
    specTilde B ⋙ specPushforward φ ≅ ModuleCat.restrictScalars φ.hom ⋙ specTilde A :=
  pushforwardTildeIso A B φ

/-- For `X` in `D(B)`, the isomorphism from the associated complex of sheaves of the restriction
of `X` along `φ` to the derived direct image of `X~` along `Spec φ`, natural in `X`. -/
def tildeDerivedPushforwardIso :
    (ModuleCat.restrictScalars φ.hom).mapDerivedCategory ⋙ specDerivedTilde A ≅
      specDerivedTilde B ⋙ specDerivedPushforward φ :=
  DerivedCategory.rightDerivedSquareIso (specDerivedPushforwardUnit φ)
    (specTildePushforwardIso φ) (by exact isIso_specDerivedPushforwardUnit_app φ)

/-- The isomorphism `tildeDerivedPushforwardIso` commutes with the shifts. -/
instance instCommShiftTildeDerivedPushforwardIsoHom :
    NatTrans.CommShift (tildeDerivedPushforwardIso φ).hom ℤ :=
  DerivedCategory.instCommShiftRightDerivedSquareIsoHom _ _ _

end AlgebraicGeometry
