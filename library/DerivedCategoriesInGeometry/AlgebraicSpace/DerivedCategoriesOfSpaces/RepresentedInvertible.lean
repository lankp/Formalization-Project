/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedZariskiTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.C1764Prereq.RepresentedRightAdjointHomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCohomologyGrowth
public import Preliminaries.CohomologyOfSheaves.CompactSubset.RestrictionUnivLE
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DerivedTwist
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorHom
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Basic
import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison

/-!
# Tensoring with an invertible module, on the small étale site of a scheme

Let `U` be a scheme, regarded as an algebraic space, and `ε` the comparison of its small étale site
with its Zariski site.  For an invertible module `M` on the Zariski site, an object `F` of the
derived category of the small étale site is zero if its derived tensor product with `ε^*M`, placed
in some degree, is zero.

## Main results

* `DCAG.AlgebraicSpace.isZero_of_isZero_tensorObj_representedZariskiPullback`

## Tags

invertible module, derived tensor product, small étale site
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

noncomputable section

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] SmallEtale.instHasSheafify
  SmallEtale.instWEqualsLocallyBijective

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (U : BigFppfOver B S hS)

/-- An invertible module on the Zariski site has an inverse for the derived tensor product. -/
theorem exists_representedZariskiDerivedTensor_iso_unit
    (M : (representedScheme B S hS U).Modules)
    [hM : DCAG.Ample.IsInvertibleModule _ M] : ∃ N : RepresentedZariskiDerived U,
      Nonempty (((representedZariskiDerivedTensor U).obj N).obj
        ((DerivedCategory.singleFunctor _ 0).obj M) ≅
          (DerivedCategory.singleFunctor _ 0).obj (SheafOfModules.unit _)) := by
  let R := Chow.twistFunctor M
  let O := SheafOfModules.unit
    (representedScheme B S hS U).ringCatSheaf
  let N₀ := (DerivedCategory.singleFunctor _ 0).obj (R.objPreimage O)
  let e := DCAG.SheafOfModules.DerivedMonoidal.interfaceTensorCanonicalIso
    (representedScheme B S hS U).zariskiRingedSite
  refine ⟨N₀, ⟨(e.app N₀).app _ ≪≫
    derivedTensorSingleIso M N₀ ≪≫ (R.mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (R.objObjPreimageIso O)⟩⟩

/-- The derived pullback `Lε^*` takes the structure sheaf of the Zariski site to that of the small
étale site. -/
theorem nonempty_representedZariskiDerivedPullback_unit_iso :
    Nonempty ((representedZariskiDerivedPullback B S hS U).obj
      ((DerivedCategory.singleFunctor _ 0).obj (SheafOfModules.unit _)) ≅
        IntegralTransform.structureObj (representedSpace U)) :=
  ⟨(representedZariskiDerivedPullbackIso B S hS U).app _ ≪≫
    ((representedZariskiModulePullback B S hS
      U).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((representedZariskiModulePullbackAssociatedModuleIso
          B S hS U).app _ ≪≫
        representedAssociatedModuleObjUnitIso B S hS U (isAlgebraicSpace_yoneda B S hS U))⟩

/-- Let `M` be an invertible module on the Zariski site of a scheme.  If `F ⊗^L Lε^*M = 0` on the
small étale site, then `F = 0`. -/
theorem isZero_of_isZero_tensorObj_representedZariskiDerivedPullback
    (M : (representedScheme B S hS U).Modules)
    [hM : DCAG.Ample.IsInvertibleModule _ M] {F : D B S hS (representedSpace U)}
    (h : IsZero (tensorObj F ((representedZariskiDerivedPullback B S hS U).obj
      ((DerivedCategory.singleFunctor _ 0).obj M)))) : IsZero F := by
  obtain ⟨N, ⟨e⟩⟩ := exists_representedZariskiDerivedTensor_iso_unit U M
  obtain ⟨e'⟩ := nonempty_representedZariskiDerivedPullback_unit_iso U
  let P := (representedZariskiDerivedPullback B S hS U).obj
    ((DerivedCategory.singleFunctor _ 0).obj M)
  let A := (representedZariskiDerivedPullback B S hS U).obj N
  let a : tensorObj A P ≅
      IntegralTransform.structureObj (representedSpace U) :=
    ((representedZariskiDerivedPullbackTensorIso U).app (N, _)).symm ≪≫
      (representedZariskiDerivedPullback B S hS U).mapIso e ≪≫ e'
  have h₁ : IsZero (tensorObj P F) :=
    h.of_iso (((tensorBraiding _).app P).app F)
  exact (isZero_tensorObj_right A h₁).of_iso
    ((IntegralTransform.tensorLeftUnitor _).symm.app F ≪≫
      ((tensor _).mapIso a.symm).app F ≪≫
        (tensorAssoc P F).app A)

/-- Let `M` be an invertible module on the Zariski site of a scheme.  If the derived tensor product
of `F` with `ε^*M`, placed in degree `i`, is zero, then `F = 0`. -/
theorem isZero_of_isZero_tensorObj_representedZariskiPullback
    (M : (representedScheme B S hS U).Modules)
    [hM : DCAG.Ample.IsInvertibleModule _ M] (i : ℤ) {F : D B S hS (representedSpace U)}
    (h : IsZero (tensorObj F ((DerivedCategory.singleFunctor _ i).obj
      ((representedZariskiModulePullback B S hS U).obj M)))) :
    IsZero F := by
  let N := (representedZariskiModulePullback B S hS U).obj M
  let e₁ : (representedZariskiDerivedPullback B S hS U).obj
      ((DerivedCategory.singleFunctor _ 0).obj M) ≅ (DerivedCategory.singleFunctor _ 0).obj N :=
    (representedZariskiDerivedPullbackIso B S hS U).app _ ≪≫
      ((representedZariskiModulePullback B S hS
        U).mapDerivedCategorySingleFunctor 0).app _
  let e₂ : ((DerivedCategory.singleFunctor _ i).obj N)⟦i⟧ ≅
      (DerivedCategory.singleFunctor _ 0).obj N :=
    ((DerivedCategory.singleFunctors _).shiftIso i 0 i (by simp)).app N
  let : ((tensor (representedSpace U)).obj F).CommShift ℤ :=
    (smallEtaleDerivedTensorProduct B S hS (representedSpace U)).commShift_right F
  have h₁ : IsZero (tensorObj F (((DerivedCategory.singleFunctor _ i).obj N)⟦i⟧)) :=
    ((shiftFunctor _ i).map_isZero h).of_iso ((((tensor _).obj F).commShiftIso i).app _)
  exact isZero_of_isZero_tensorObj_representedZariskiDerivedPullback U M
    (h₁.of_iso (((tensor _).obj F).mapIso (e₁ ≪≫ e₂.symm)))

end DCAG.AlgebraicSpace
