/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleToposPushforwardSingleUnit.lean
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
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.ModulesOnSites.LocallyBijective
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDerivedModulePushforwardSingle
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleUnitTransport

/-!
# The map from the direct image of a module to its derived direct image

Let `f : X ⟶ Y` be a morphism of algebraic spaces. The map `f_* M ⟶ Rf_* M` is defined for the small
étale sites and for the small étale ringed topoi, and the two agree.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleToposPushforwardSingleUnit`: the map for the small étale ringed
  topoi.

## Main results

* `smallEtaleToposPushforwardSingleUnit_eq_comp_modulePushforwardSingleToDerived`: it agrees with
  the map for the small étale sites.

## Implementation notes

The two direct images of modules are equal, but not by definition. So the maps are compared as
natural transformations.

## References

* [Stacks Project, Tag 073H](https://stacks.math.columbia.edu/tag/073H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward (derivedPushforward pushforwardOnHomotopy)

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS}

/-- The map `f_* M ⟶ RF(M)` for a right derived functor `RF` of the direct image is
`DCAG.DerivedFunctor.singleUnit`. -/
theorem modulePushforwardSingleToRightDerived_eq_singleUnit (f : X ⟶ Y)
    (RF : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF) :
    modulePushforwardSingleToRightDerived B S hS f RF α =
      DCAG.DerivedFunctor.singleUnit (modulePushforward B S hS f) RF α := by
  ext M
  simp [modulePushforwardSingleToRightDerived, DCAG.DerivedFunctor.singleUnit]

/-- The map `f_* M ⟶ Rf_* M` for the morphism of small étale ringed topoi of `f`. -/
def smallEtaleToposPushforwardSingleUnit (f : X ⟶ Y) :
    (smallEtaleRingedToposHom B S hS f).pushforwardModules ⋙ DerivedCategory.singleFunctor _ 0 ⟶
      DerivedCategory.singleFunctor _ 0 ⋙
        derivedPushforward (X := smallEtaleRingedTopos B S hS X)
          (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f) :=
  DCAG.DerivedFunctor.singleUnit _ _
    ((pushforwardOnHomotopy (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y)
      (smallEtaleRingedToposHom B S hS f)).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedTopos B S hS X).O)) (ComplexShape.up ℤ)))

/-- The map `f_* M ⟶ Rf_* M` for the small étale ringed topoi is that for the small étale sites. -/
theorem smallEtaleToposPushforwardSingleUnit_eq_comp_modulePushforwardSingleToDerived
    (f : X ⟶ Y) :
    smallEtaleToposPushforwardSingleUnit B S hS f =
      (Functor.isoWhiskerRight (eqToIso (pushforwardModules_eq_modulePushforward B S hS f))
          (DerivedCategory.singleFunctor _ 0)).hom ≫ modulePushforwardSingleToDerived B S hS f :=
  (DCAG.DerivedFunctor.singleUnit_eq_comp_eqToHom (modulePushforward B S hS f)
      (smallEtaleRingedToposHom B S hS f).pushforwardModules
      (hw₂ := additive_smallEtaleRingedToposHom_pushforwardModules B S hS f)
      (pushforwardModules_eq_modulePushforward B S hS f) _ _ _).trans
    (congrArg (_ ≫ ·) (modulePushforwardSingleToRightDerived_eq_singleUnit B S hS f _ _).symm)

end AlgebraicGeometry.Space
