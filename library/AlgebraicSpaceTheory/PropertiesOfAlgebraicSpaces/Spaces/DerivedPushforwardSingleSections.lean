/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedPushforwardSingleSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentAscendingChain
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageSectionsOverChart
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentIdealMeet
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.SingleObject
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.Schemes.IdealSheafComapMul

/-!
# Cohomology sheaves of the derived direct image of a module

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `𝓜` an `𝒪_X`-module. The derived direct image
`Rf_*(𝓜[0])` of `𝓜` placed in degree `0` has cohomology sheaves the higher direct images,
`H^n(Rf_*(𝓜[0])) = R^n f_*𝓜`. When these are acyclic for global sections on `Y`, their global
sections are the derived functors of `Γ(Y, f_* −)`.

## Main results

* `AlgebraicGeometry.Space.homologyDerivedModulePushforwardSingleZeroIso`:
  `H^n(Rf_*(𝓜[0])) ≅ R^n f_*𝓜`.
* `AlgebraicGeometry.Space.globalSectionsHomologyDerivedModulePushforwardSingleIso`:
  `Γ(Y, H^n(Rf_*(𝓜[0]))) ≅ R^n(Γ(Y, f_* −))(𝓜)`, given that the higher direct images are acyclic for
  global sections on `Y`.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives
attribute [local instance] isGrothendieckAbelian_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS}

/-- The cohomology sheaves of `Rf_*(𝓜[0])` are the higher direct images:
`H^n(Rf_*(𝓜[0])) ≅ R^n f_*𝓜` for a morphism `f` of algebraic spaces and an `𝒪_X`-module `𝓜`. -/
def homologyDerivedModulePushforwardSingleZeroIso (f : X ⟶ Y)
    (M : Modules.{u, u} B S hS X.1 X.2) (n : ℕ) :
    (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) n).obj
      ((DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj
        ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
      ((modulePushforward B S hS f).rightDerived n).obj M :=
  DCAG.DerivedFunctor.homologyTotalRightDerivedSingleIso (modulePushforward B S hS f) _
    ((DCAG.DerivedFunctor.homotopyMap (modulePushforward B S hS f)).totalRightDerivedUnit
      DerivedCategory.Qh _)
    DCAG.Cohomology.Localization.enoughKInjectives M n

/-- Global sections of the cohomology sheaves of `Rf_*(𝓜[0])`:
`Γ(Y, H^n(Rf_*(𝓜[0]))) ≅ R^n(Γ(Y, f_* −))(𝓜)` when the higher direct images of `𝓜` are acyclic for
global sections on `Y`. -/
def globalSectionsHomologyDerivedModulePushforwardSingleIso (f : X ⟶ Y)
    (M : Modules.{u, u} B S hS X.1 X.2) (hcoh : AcyclicHigherDirectImages B S hS f M) (n : ℕ) :
    (DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))).obj
      ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) n).obj
        ((DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj
          ((DerivedCategory.singleFunctor _ 0).obj M))) ≅
      ((modulePushforward B S hS f ⋙
        DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS Y.1 Y.2).O))).rightDerived n).obj M :=
  (DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))).mapIso
    (homologyDerivedModulePushforwardSingleZeroIso B S hS f M n) ≪≫
  (globalSectionsRightDerivedIso B S hS f M hcoh n).symm

end AlgebraicGeometry.Space
