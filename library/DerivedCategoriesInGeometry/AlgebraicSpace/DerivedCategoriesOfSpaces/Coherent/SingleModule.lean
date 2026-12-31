/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FormalFunctionsGeometricStalk
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforwardExactness
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforwardRightExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardExactSequence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedModules
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DerivedCategories.DerivedCategory.HigherDerivedFunctors
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Bounded
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoherentProperSupport
import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.StandardTStructure
import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceWeakSerre
import Preliminaries.CohomologyOnSites.Slice.FlatLocality
import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimensionPlus
import Preliminaries.DerivedCategories.FinitelyBuilt
import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
import SchemeTheory.Divisors.NormInvertible.Recognition
import SchemeTheory.Divisors.ReflexiveStalk.Basic
import SchemeTheory.Divisors.TwistedSheaf.StepAssembly

/-!
# Modules placed in one degree

A module placed in one degree as an object of the derived category: coherence, support and direct
image.

## Main definitions

* `DirectImageLocalization.singleAt`: the complex `M[-a]` of a module `M`, placed in degree `a`.
* `DirectImageLocalization.homologyPushSingleIso`: `H^n(Rf_* G) = R^n f_* G`.
* `Examples.Elliptic.singlePushIso`: `Rg_*(M[0]) ≅ (g_*M)[0]` for a closed immersion, naturally in
  the module `M`: `g_*` is exact (Stacks 08KS for spaces), so its total right derived functor `Rg_*`
  is the functor it induces on derived categories.

## Main results

* `DirectImageLocalization.dminusCoh_singleAt`: a coherent module, placed in one degree, lies in
  $D^-_{coh}(X)$.
* `DirectImageLocalization.supp_singleAt_subset_iff`: the support of a module placed in one degree
  is the support of the module.
* `DirectImageLocalization.dbCohSupported_singleAt`: a coherent module supported on `T`, placed in
  one degree, lies in $D^b_{coh,T}(X)$.

## References

* [Stacks Project](https://stacks.math.columbia.edu)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
    AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

namespace DCAG.DirectImageLocalization

variable {f : Y ⟶ X}

/-- The complex `M[-a]` of a module `M`, placed in degree `a`.  An abbreviation, so that the lemmas
on `DerivedCategory.singleFunctor` apply. -/
abbrev singleAt (X : AlgebraicSpaces B S hS) (a : ℤ) :
    Space.Modules.{u, u} B S hS X.1 X.2 ⥤ D B S hS X :=
  DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) a

/-- A coherent module, placed in one degree, lies in $D^-_{coh}(X)$. -/
lemma dminusCoh_singleAt (a : ℤ) {M : Space.Modules.{u, u} B S hS X.1 X.2} (hM : coh X M) :
    DminusCoh X ((singleAt X a).obj M) :=
  ⟨(DerivedCategoryB.isBounded_singleFunctor_obj a M).2,
    DerivedCategoryB.derivedCategoryB_singleFunctor_obj _ (isWeakSerre_coh X) a hM⟩

instance (a : ℤ) (M : Space.Modules.{u, u} B S hS X.1 X.2) : ((singleAt X a).obj M).IsLE a :=
  inferInstanceAs (((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) a).obj
    M).IsLE a)

instance (a : ℤ) (M : Space.Modules.{u, u} B S hS X.1 X.2) : ((singleAt X a).obj M).IsGE a :=
  inferInstanceAs (((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) a).obj
    M).IsGE a)

/-- `H^n(Rf_* G) = R^n f_* G`. -/
def homologyPushSingleIso (f : Y ⟶ X) (G : Space.Modules.{u, u} B S hS Y.1 Y.2) (n : ℕ) :
    (DerivedCategory.homologyFunctor _ (n : ℤ)).obj ((push f).obj ((singleAt Y 0).obj G)) ≅
      moduleHigherPushforward B S hS f G n :=
  (DerivedCategory.homologyFunctor _ (n : ℤ)).mapIso
      ((smallEtaleDerivedModulePushforwardIso B S hS f).app _) ≪≫
    homologyDerivedModulePushforwardSingleIso B S hS f G 0 n n (by lia)

/-- The support of a module placed in one degree is the support of the module. -/
lemma supp_singleAt_subset_iff (a : ℤ) {M : Space.Modules.{u, u} B S hS X.1 X.2}
    {T : Set (Pts X)} : supp X ((singleAt X a).obj M) ⊆ T ↔ supportedModules B S hS X T M := by
  let e := (DerivedCategory.singleFunctorCompHomologyFunctorIso
    (Space.Modules.{u, u} B S hS X.1 X.2) a).app M
  refine ⟨fun h ↦ WeakApproximability.supportOfSheaf_subset_of_iso _ T e
    ((Set.subset_iUnion _ a).trans h), fun h ↦ Set.iUnion_subset fun j ↦ ?_⟩
  obtain rfl | hj := eq_or_ne j a
  · exact WeakApproximability.supportOfSheaf_subset_of_iso _ T e.symm h
  · refine WeakApproximability.supportOfSheaf_subset_of_isZero _ T ?_
    obtain h | h := hj.lt_or_gt
    · exact DerivedCategory.isZero_of_isGE _ a j h
    · exact DerivedCategory.isZero_of_isLE _ a j h

/-- A coherent module supported on `T`, placed in one degree, lies in $D^b_{coh,T}(X)$. -/
lemma dbCohSupported_singleAt (hX : IsNoetherianSpace X)
    {M : Space.Modules.{u, u} B S hS X.1 X.2} {T : Set (Pts X)} (a : ℤ) (hM : coh X M)
    (h : supportedModules B S hS X T M) : DbCohSupported X T ((singleAt X a).obj M) := by
  refine ⟨(BaseChange.dbCoh_iff_of_isNoetherian hX _).2
    ⟨DerivedCategoryB.isBounded_singleFunctor_obj a M, ?_⟩,
    (supp_singleAt_subset_iff a).2 h⟩
  rw [coh_eq_isCoherent] at hM
  exact DerivedCategoryB.derivedCategoryB_singleFunctor_obj _
    (isWeakSerre_isCoherent B S hS X.1 X.2) a hM

end DCAG.DirectImageLocalization

namespace DCAG.Examples.Elliptic

variable (g : X ⟶ Y)

/-- **`Rg_*(M[0]) ≅ (g_*M)[0]` for a closed immersion**, naturally in the module `M`: `g_*` is
exact (Stacks 08KS for spaces), so its total right derived functor `Rg_*` is the functor it
induces on derived categories. -/
def singlePushIso (hg : IsClosedImmersion B S hS g.hom) :
    DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0 ⋙ push g ≅
      modulePushforward B S hS g ⋙ DerivedCategory.singleFunctor _ 0 := by
  have := preservesFiniteColimits_modulePushforward_of_isClosedImmersion B S hS g hg
  have := modulePushforward_additive B S hS g
  have := isRightAdjoint_modulePushforward B S hS g
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  exact Functor.isoWhiskerLeft _ (smallEtaleDerivedModulePushforwardIso B S hS g ≪≫
    Functor.rightDerivedIsoMapDerivedCategory (modulePushforward B S hS g) _
      (Functor.totalRightDerivedUnit _ _ _)) ≪≫
    (modulePushforward B S hS g).mapDerivedCategorySingleFunctor 0

end DCAG.Examples.Elliptic
