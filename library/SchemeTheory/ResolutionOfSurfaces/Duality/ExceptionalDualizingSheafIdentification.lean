/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ExceptionalDualizingSheafIdentification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportQuasicoherentAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SingleQuasiCoherent
public import Preliminaries.Categories.Abelian.RightDerivedTransport
public import Preliminaries.Categories.Abelian.SerreClass.WeakInverseImage
public import Preliminaries.CohomologyOfSheaves.DerivedFunctors.BoundedBelowComparison
public import Preliminaries.CohomologyOfSheaves.DerivedGlobalSectionsPushforward
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaDerived
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafHomExactness
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafFromStructureSheaf
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.ExtSequence
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOnSites.Cech.InjectivePresheafVanishing
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.CoarseningDerivedEquivalence
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.CohomologyOnSites.DerivedTensor.DegreeZeroTensorProduct
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexSingleSource
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexVanishingDifferential
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.GeneratingFamily
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.BaseChange
public import Preliminaries.CohomologyOnSites.Perfect.DualTensorSheafHom
public import Preliminaries.CohomologyOnSites.Perfect.DualityPairing
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjects
public import Preliminaries.CommutativeAlgebra.Blowup.RegularSurfaceBlowup
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.Length.Finiteness
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.DerivedCategories.AffineMorphismCohomology.AcyclicQuasiIso
public import Preliminaries.DerivedCategories.CompactGluing
public import Preliminaries.DerivedCategories.DerivedCategory.InjectiveRepresents
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategoryModel
public import Preliminaries.DerivedCategories.DerivedFunctorOfAnAcyclicComplex
public import Preliminaries.DerivedCategories.Duality.KoszulOrthogonality.Abstract
public import Preliminaries.DerivedCategories.GeneratingFamilyAlongAdjunction
public import Preliminaries.DerivedCategories.HomotopyColimitCoprojections
public import Preliminaries.DerivedCategories.ProjectiveHomologyCoproduct
public import Preliminaries.DerivedCategories.RightAdjointCoproducts
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationOfSubsingleton
public import Preliminaries.ModulesOnSites.Sheaf.FlatIdealTorsionFree
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.TensorConstructionsAgree
public import Preliminaries.MoreOnAlgebra.Blowup
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import Preliminaries.MoreOnAlgebra.Duality.KoszulOrthogonality.AffineDetection
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison
public import Preliminaries.MoreOnAlgebra.Dualizing.ExtRegularElement
public import Preliminaries.MoreOnAlgebra.Dualizing.OverField
public import Preliminaries.MoreOnAlgebra.Dualizing.ResidueFieldShift
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality.BaseChange
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.DirectSum
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Indecomposable
public import Preliminaries.MoreOnAlgebra.Truncation.DerivedKoszulObject
public import SchemeTheory.AlgebraicCurves.VanishingResults.DerivedSectionsAmplitude
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.GlobalSheafCohomology
public import SchemeTheory.CohomologyOfSchemes.CohomologyZeroLinear.Basic
public import SchemeTheory.CohomologyOfSchemes.ExtFromStructureSheaf
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.ModuleDirectSums
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import SchemeTheory.CohomologyOfSchemes.IdealPowerQuotientUniformBound
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperClosedSubset
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.VanishingCriterion
public import SchemeTheory.CohomologyOfSchemes.StalkFormalFunctionsComparison
public import SchemeTheory.ConstructionsOfSchemes.CompactOpenSuperset
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.DegreeOneCover
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineGeneration
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistTransition
public import SchemeTheory.Descent.Etale.FpqcDescentApplication.OpenImmersion
public import SchemeTheory.Descent.LocalProperties.SerreCondition
public import SchemeTheory.Descent.QuasiCoherentModulesAndAffines
public import SchemeTheory.Descent.QuasicoherentAbelian
public import SchemeTheory.Descent.SchemeProperty.UniversallyInjective
public import SchemeTheory.Descent.SmallAffineRingedTopos
public import SchemeTheory.Divisors.CodimOneSubscheme.ProjHeightOne
public import SchemeTheory.Divisors.DivisorPicardClass
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Divisors.EffectiveCartier.DimensionDrop
public import SchemeTheory.Divisors.EffectiveCartier.SumSequence
public import SchemeTheory.Divisors.IdealSheafPullbackComap
public import SchemeTheory.Divisors.IdealTimesModule
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.Divisors.Transform.Birational
public import SchemeTheory.Divisors.TwistOneIdealSheaf
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.Divisors.TwoGeneratorQuotient
public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSite
public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.ModuleSupport
public import SchemeTheory.LimitsOfSchemes.ContractingRationalCurves
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree
public import SchemeTheory.LimitsOfSchemes.Descending.ResidueField
public import SchemeTheory.LimitsOfSchemes.FiniteAffineCover
public import SchemeTheory.LimitsOfSchemes.ProperLimitOfFiniteTypeOverZ
public import SchemeTheory.LocalCohomology.LocalCohomology.CoherentPushforwardCriterion
public import SchemeTheory.MoreOnFlatness.Blowup.DominatedByBlowup
public import SchemeTheory.MoreOnFlatness.Flattening.Compactifications
public import SchemeTheory.MoreOnMorphisms.FibreDimension.IntegralReduction
public import SchemeTheory.MoreOnMorphisms.GeometricallyConnectedFibre
public import SchemeTheory.MoreOnMorphisms.SteinFactorization.ConnectedFibresOverField
public import SchemeTheory.MoreOnMorphisms.SteinFactorization.FlatBaseChange
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.AffineOpenHom
public import SchemeTheory.MorphismsOfSchemes.Birational.Dominant
public import SchemeTheory.MorphismsOfSchemes.Birational.IsoOverDenseOpen
public import SchemeTheory.MorphismsOfSchemes.Differentials.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
public import SchemeTheory.MorphismsOfSchemes.Fiber.Proper
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.Normalization.BirationalIsIso
public import SchemeTheory.MorphismsOfSchemes.Normalization.GenericPointResidueSpectrum
public import SchemeTheory.MorphismsOfSchemes.Support.StalkIdeal
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.CartesianQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentCartesian
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.Schemes.QuasiCoherent.AffineTildeComplexes
public import SchemeTheory.Schemes.QuasiCoherent.Coherator.FlatPullback
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentDenseSubsiteReflection
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk
public import SchemeTheory.Varieties.NormalizationBaseChangeBirational.Basic
public import SchemeTheory.Varieties.ProjectiveSpace.HyperplaneTwistSequence
public import SchemeTheory.Varieties.TwistedSheaf.ZeroDimensionalTensor

/-!
# Derived functors in two models of the derived category

A choice of the derived category of an abelian category is an instance of `HasDerivedCategory`. Two
choices are compared by the equivalence `DCAG.Perfect.derivedEquivalence`.

## Main definitions

* `DCAG.DerivedModel.modelCompQhIso`: the equivalence identifies the two localization functors of
  the homotopy category.
* `DCAG.DerivedModel.modelSingleFunctorIso`: it identifies the two functors of an object in one
  degree.
* `DCAG.Duality.AnyModel.derivedSheafHomExactSupportModelIso`: it identifies the two derived
  functors of sheaf Hom with exact support.

## References

* [Stacks Project, Tag 079Q](https://stacks.math.columbia.edu/tag/079Q)
* [Stacks Project, Tag 0A9X](https://stacks.math.columbia.edu/tag/0A9X)
* [Stacks Project, Tag 0B64](https://stacks.math.columbia.edu/tag/0B64)
-/

attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction
open DCAG.Perfect (derivedEquivalence)
open DCAG.Duality (singleQuasiCoherent)
open DCAG.DerivedModel (modelHomologyFunctorIso rightDerivedModelIso)

universe w z u v

namespace DCAG.DerivedModel

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The comparison of two derived categories identifies the two localization functors of the
homotopy category. -/
def modelCompQhIso (h₁ : HasDerivedCategory.{w} A) (h₂ : HasDerivedCategory.{z} A) :
    @DerivedCategory.Qh A _ _ h₁ ⋙ (derivedEquivalence h₁ h₂).functor ≅
      @DerivedCategory.Qh A _ _ h₂ :=
  Localization.compUniqFunctor _ _ _

/-- The comparison of two derived categories identifies the two functors that place an object in
degree `n`. -/
def modelSingleFunctorIso (h₁ : HasDerivedCategory.{w} A) (h₂ : HasDerivedCategory.{z} A)
    (n : ℤ) :
    @DerivedCategory.singleFunctor A _ _ h₁ n ⋙ (derivedEquivalence h₁ h₂).functor ≅
      @DerivedCategory.singleFunctor A _ _ h₂ n :=
  Functor.associator (CochainComplex.singleFunctor A n) (@DerivedCategory.Q A _ _ h₁)
      (derivedEquivalence h₁ h₂).functor ≪≫
    Functor.isoWhiskerLeft (CochainComplex.singleFunctor A n) (modelCompQIso h₁ h₂)

end DCAG.DerivedModel

namespace DCAG.Duality.AnyModel

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- The derived functors `R ℰom(𝒪_Z, -)` of sheaf Hom with exact support along a closed quotient
morphism, for two choices of the derived categories, agree under the comparisons of these. -/
def derivedSheafHomExactSupportModelIso
    (hX₁ : HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing S.X)))
    (hZ₁ : HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing S.Z)))
    (hX₂ : HasDerivedCategory.{z} (SheafOfModules.{u} (structureSheafRing S.X)))
    (hZ₂ : HasDerivedCategory.{z} (SheafOfModules.{u} (structureSheafRing S.Z))) :
    @derivedSheafHomExactSupport S hX₁ hZ₁ ⋙ (derivedEquivalence hZ₁ hZ₂).functor ≅
      (derivedEquivalence hX₁ hX₂).functor ⋙ @derivedSheafHomExactSupport S hX₂ hZ₂ :=
  rightDerivedModelIso
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing S.X))
      (ComplexShape.up ℤ))
    (@derivedSheafHomExactSupportComparison S hX₁ hZ₁)
    (@derivedSheafHomExactSupportComparison S hX₂ hZ₂)
    (DCAG.DerivedModel.modelCompQhIso hX₁ hX₂)
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DCAG.DerivedModel.modelCompQhIso hZ₁ hZ₂))

end DCAG.Duality.AnyModel
