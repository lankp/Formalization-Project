/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/CohomologyBaseChangeProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeCoefficients
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeFinitePresentation
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral

/-!
# Cohomology and base change for proper flat morphisms

## Main results

* `AlgebraicGeometry.Space.isPerfect_derivedModulePushforward_and_isIso_baseChange_of_isFlat`: the
  derived direct image of a perfect complex along a proper flat morphism of finite presentation is
  perfect and commutes with every base change.

## References

* [Stacks Project, Tag 0CTM](https://stacks.math.columbia.edu/tag/0CTM)
* [Stacks Project, Tag 0A1P](https://stacks.math.columbia.edu/tag/0A1P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
-- global `HasDerivedCategory` instances in scope here (`Homology/DerivedCategory/LocallySmall` and
-- others) compete with the standard model in which the derived functors used here are stated
attribute [-instance] AlgebraicGeometry.RingedSpace.hasDerivedCategoryOXMod
  DCAG.ModulesOnACategory.QuasiCoherentEquivalence.derivedPresheafCategory
  AlgebraicGeometry.SmallEtale.hasDerivedCategory_smallEtaleRingedSite
  DCAG.DerivedQCoh.hasDerivedCategoryQuasicoherent
attribute [local instance] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- Let `f : X ⟶ Y` be proper, flat and of finite presentation, and `E` a perfect complex on `X`.
Then `Rf_* E` is perfect, and the base change map `Lg^* Rf_* E ⟶ Rf'_* L(g')^* E` of every cartesian
square is an isomorphism. -/
@[stacks 0CTM "(1)"]
theorem isPerfect_derivedModulePushforward_and_isIso_baseChange_of_isFlat (f : X ⟶ Y)
    (hfp : IsProper B S hS f.hom) (hfl : IsFlat B S hS f.hom)
    (hf : IsFinitePresentation B S hS f.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS Y.1 Y.2)
        ((derivedModulePushforward B S hS f).obj E) ∧
      ∀ {X' Y' : AlgebraicSpaces B S hS} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
        (sq : IsPullback g' f' f g),
        IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E) := by
  refine ⟨?_, fun g f' g' sq =>
    isIso_smallEtaleDerivedBaseChangeMap_of_isFlat sq hf.2.1 hf.2.2 hfl E
      (qcohDerived_of_isPerfect_derivedCategoryB X E hE)⟩
  have h := isPerfect_derivedModulePushforward_derivedTensor_single f hf E hE
    (structureSheafModule B S hS X) inferInstance
    (isFlatOver_structureSheafModule B S hS f hfl)
    (hasProperSupport_structureSheafModule B S hS f hfp _) 0
  exact isPerfect_of_iso B S hS h ((derivedModulePushforward B S hS f).mapIso
    ((smallEtaleDerivedTensorProduct B S hS X).unitNatIso.app E))

end AlgebraicGeometry.Space

end
