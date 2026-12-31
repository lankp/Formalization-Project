/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedModulePushforwardLeftTExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedPushforwardBoundedBelow
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectImage

/-!
# The derived direct image preserves lower bounds

## Main definitions

* `AlgebraicGeometry.Space.derivedModulePushforwardIsoTotalRightDerived`: the derived direct image
  is the total right derived functor of the direct image of modules.

## Main results

* `AlgebraicGeometry.Space.isGE_derivedModulePushforward_obj_of_isGE`: if `K` is in degrees `≥ n`,
  then so is `Rf_* K`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] isGrothendieckAbelian_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS}

/-- The derived direct image is isomorphic to the total right derived functor of the direct image of
modules. -/
def derivedModulePushforwardIsoTotalRightDerived (f : X ⟶ Y) :
    derivedModulePushforward B S hS f ≅
      DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f) :=
  Functor.rightDerivedUnique _ _ (derivedModulePushforwardUnit B S hS f)
    ((DCAG.DerivedFunctor.homotopyMap (modulePushforward B S hS f)).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces. If `K` is in degrees `≥ n`, then so is `Rf_*
K`. -/
theorem isGE_derivedModulePushforward_obj_of_isGE (f : X ⟶ Y)
    (K : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (n : ℤ) (hK : K.IsGE n) :
    ((derivedModulePushforward B S hS f).obj K).IsGE n :=
  have := isGE_derivedModulePushforward_obj B S hS f K n hK
  DerivedCategory.TStructure.t.isGE_of_iso
    ((derivedModulePushforwardIsoTotalRightDerived B S hS f).app K).symm n

end AlgebraicGeometry.Space

end
