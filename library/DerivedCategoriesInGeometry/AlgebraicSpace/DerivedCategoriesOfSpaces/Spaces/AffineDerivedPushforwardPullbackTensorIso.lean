/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDerivedPushforwardPullbackTensorIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Separated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedFunctorAmplitudeUnbounded
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackBounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisExt
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforwardDirectSums
public import Preliminaries.CohomologyOnSites.DerivedTensor.InterfaceShiftedUnit
public import Preliminaries.CohomologyOnSites.DerivedTensor.SheafTensorColimits
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialSurjectivity
public import Preliminaries.MoreOnAlgebra.Devissage.CompactGeneratedNatTransLocallySmall
public import Preliminaries.MoreOnAlgebra.Devissage.IsoLocusOfNatTrans
public import SchemeTheory.Schemes.TopoiBridge.ClosedImmersion

/-!
# Shifts of the structure sheaf, and affine morphisms of algebraic spaces

The object `𝒪_Y[n]` of `D(𝒪_Y)` is the structure sheaf placed in degree `-n`.  An affine morphism of
algebraic spaces is quasi-compact and quasi-separated.

## Main definitions

* `AlgebraicGeometry.Space.structureDerivedShiftIso`

## Main results

* `AlgebraicGeometry.Space.isQuasiCompact_of_isAffineHom_hom`
* `AlgebraicGeometry.Space.isQuasiSeparated_of_isAffineHom_hom`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] isGrothendieckAbelian_modules_ringUniverse
  DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- The object `𝒪_Y[n]` is the structure sheaf placed in degree `-n`. -/
def structureDerivedShiftIso (Y : AlgebraicSpaces B S hS) (n : ℤ) :
    (structureDerived Y)⟦n⟧ ≅ DerivedCategory.Q.obj
      (DCAG.SheafOfModules.singleUnitComplex (smallEtaleRingedTopos B S hS Y).O (-n)) :=
  ((DerivedCategory.singleFunctors _).shiftIso n (-n) 0 (by lia)).app _ ≪≫
    (DerivedCategory.singleFunctorIsoCompQ _ (-n)).app _

/-- An affine morphism of algebraic spaces is quasi-compact. -/
theorem isQuasiCompact_of_isAffineHom_hom (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom) :
    IsQuasiCompact B S hS f.hom :=
  isQuasiCompact_of_isAffineHom B S hS f.hom X.2 Y.2 hf

/-- An affine morphism of algebraic spaces is quasi-separated. -/
theorem isQuasiSeparated_of_isAffineHom_hom (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom) :
    IsQuasiSeparated B S hS f.hom :=
  isQuasiSeparated_of_isSeparated B S hS (isSeparated_of_isAffineHom B S hS f.hom X.2 Y.2 hf)

end AlgebraicGeometry.Space
