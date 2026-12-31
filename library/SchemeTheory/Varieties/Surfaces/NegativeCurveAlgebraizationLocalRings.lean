/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Surfaces/NegativeCurveAlgebraizationLocalRings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.FiniteTypeOverField
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.Limits.InverseSystemDifference
public import Preliminaries.Categories.Subobject.Quotient
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.CohomologyOverAnOpenSubset
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.StructureSheaf
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafFromStructureSheaf
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.OpcyclesFinitePresentation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.ProjectionFormula.Locality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.LocalApproximation
public import Preliminaries.CohomologyOfSheaves.Sheaves.ClosedImmersion.AbelianCohomology
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOnSites.Cech.InjectivePresheafVanishing
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.BaseChange
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
public import Preliminaries.CommutativeAlgebra.Category.Ring.UnitsFunctor
public import Preliminaries.CommutativeAlgebra.LocalRing.IdempotentElem
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CommutativeAlgebra.SymmetricAlgebra.FinitePresentation
public import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleMorphismHomology
public import Preliminaries.DerivedCategories.Functor
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleShift
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedRegularModule
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.BaseRingLinear
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkComplexIso
public import Preliminaries.ModulesOnSites.Sheaf.LargeModuleUniverse
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictSheafTensorAgree
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.ModulesOnSites.Sheaf.PullbackSheafTensorMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.TensorRightScalar
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedLocalization
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinRegularElement
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalCohomology.LocalDualityExt
public import Preliminaries.MoreOnAlgebra.ExtendMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeIsomorphism
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingConstruction
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.DirectSum
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Indecomposable
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.RegularLocal
public import Preliminaries.MoreOnAlgebra.RightKanExtension
public import Preliminaries.MoreOnAlgebra.SpecialFibre
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.IsTriangulated
public import Preliminaries.MoreOnAlgebra.Tor.Flat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.StalkTensor
public import Preliminaries.SheavesOfModules.TensorProductSections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.AlgebraicAndFormalGeometry.Algebraization.CoherentTripleUnit
public import SchemeTheory.AlgebraicAndFormalGeometry.AlgebraizeAffine
public import SchemeTheory.AlgebraicAndFormalGeometry.AmpleFormalSystemAmbient
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.GradedSplitting
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientDerivedLimit
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionCriteria.BaseAdicCompletion
public import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange
public import SchemeTheory.AlgebraicCurves.GenusCurve.Basic
public import SchemeTheory.AlgebraicCurves.VanishingResults.GlobalSectionsGeneration
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualPullback
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.FiniteLocallyFree
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.AffineMorphismEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.ChowNoetherian.Basic
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionSections
public import SchemeTheory.CohomologyOfSchemes.CoefficientScalars
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Support
public import SchemeTheory.CohomologyOfSchemes.Devissage
public import SchemeTheory.CohomologyOfSchemes.FiniteSurjectiveAffine
public import SchemeTheory.CohomologyOfSchemes.GlobalFunctions
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Descending
public import SchemeTheory.CohomologyOfSchemes.IdealPowerQuotientUniformBound
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperSupport
public import SchemeTheory.CohomologyOfSchemes.StalkFormalFunctionsComparison
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceOfModule
public import SchemeTheory.ConstructionsOfSchemes.Constructions.SymmetricAlgebraAffinePieces
public import SchemeTheory.ConstructionsOfSchemes.HighTwistDevissage.FiniteSum
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.StructureRestriction
public import SchemeTheory.ConstructionsOfSchemes.ProjModelStructureMap.ComparisonNatural
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.TwistTrivialization
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Morphism
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceModuli.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualBijective
public import SchemeTheory.ConstructionsOfSchemes.TwoAffineCech.SquareModel
public import SchemeTheory.Descent.FlatBaseChangeComparison
public import SchemeTheory.Divisors.AssociatedPointPrime.Basic
public import SchemeTheory.Divisors.CartierCentre
public import SchemeTheory.Divisors.EffectiveCartier.SumSequence
public import SchemeTheory.Divisors.EffectiveCartier.UFDExtensionInvertibleGlobal
public import SchemeTheory.Divisors.EffectiveCartierStalk.VanishingIdealStalk
public import SchemeTheory.Divisors.IntegralDivisorMultiplicity
public import SchemeTheory.Divisors.InvertibleQuotient.EpiIso
public import SchemeTheory.Divisors.PicardUFD.ProjectiveSpace
public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalBaseChange
public import SchemeTheory.Divisors.RegularImmersion.FlatCartierFibre
public import SchemeTheory.Divisors.Transform.GenericPoints
public import SchemeTheory.Divisors.TwoGeneratorQuotient
public import SchemeTheory.EtaleCohomology.CohomologyOfAPoint
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleBasics.NormalCrossings.SmoothPullback
public import SchemeTheory.EtaleMorphismsOfSchemes.ResidueFieldOfFibre
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaRestrictionSections
public import SchemeTheory.GroupoidSchemes.Subgroups.Defs
public import SchemeTheory.LimitsOfSchemes.Descending.ResidueField
public import SchemeTheory.LimitsOfSchemes.FiniteAffineCover
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.Induction
public import SchemeTheory.LimitsOfSchemes.ProperLimitOfFiniteTypeOverZ
public import SchemeTheory.LocalCohomology.BaseChangeGeneralSupport.ComparisonMap
public import SchemeTheory.LocalCohomology.LocalCohomology.CoherentPushforwardCriterion
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Fibres
public import SchemeTheory.MoreOnMorphisms.GeometricallyConnectedFibre
public import SchemeTheory.MoreOnMorphisms.SteinFactorization.ConnectedFibresOverField
public import SchemeTheory.MoreOnMorphisms.SteinFactorization.FlatBaseChange
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.AffineOpenHom
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.QuasicoherentPushforward
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.UniversalProperty
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.MorphismsOfSchemes.Birational.Dominant
public import SchemeTheory.MorphismsOfSchemes.Fiber.Proper
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.ChartBoxSectionGeneration
public import SchemeTheory.MorphismsOfSchemes.Normalization.GenericPointResidueSpectrum
public import SchemeTheory.MorphismsOfSchemes.Projective.QuasiProjectiveOverAmpleBase
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.Immersion
public import SchemeTheory.MorphismsOfSchemes.SectionRatioNoAmple.Pullback
public import SchemeTheory.MorphismsOfSchemes.Smooth.FibreRegularity
public import SchemeTheory.PicardSchemesOfCurves.CurveDegree
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.FamilyDivisor
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.DegreeComponent
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.FibreDegree
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.FibreRank
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicardBasePoints
public import SchemeTheory.PropertiesOfSchemes.AmpleTheory.Basic
public import SchemeTheory.PropertiesOfSchemes.CardinalGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Regular
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import SchemeTheory.Schemes.AffineBaseChange.StructureSheaf
public import SchemeTheory.Schemes.ClopenIdempotent
public import SchemeTheory.Schemes.Cohomology.Cech.StandardCoverCofinality
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import SchemeTheory.TopologiesOnSchemes.Ph.ProperImmersion
public import SchemeTheory.Varieties.BirationalCurveFinite.Basic
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.Varieties.Curve.DivisorDegreeTwist
public import SchemeTheory.Varieties.Curve.NonpositiveDegreeSection
public import SchemeTheory.Varieties.Curve.ProjectiveCompletionDiscreteValuation
public import SchemeTheory.Varieties.EulerChar.HilbertPolynomialNumerical
public import SchemeTheory.Varieties.Geometric.BirationalIsomorphismLocusCodimensionZero
public import SchemeTheory.Varieties.NumericalIntersections.Additivity
public import SchemeTheory.Varieties.ProjectiveSpace.SmoothProjectiveVariety
public import SchemeTheory.Varieties.ProperSectionsGeom.Basic
public import SchemeTheory.Varieties.TwoAffineCech.CurveCover

/-!
# Schemes with a local ring of global functions are connected

A local ring has no idempotents other than `0` and `1`. The open and closed subsets of a scheme are
the nonvanishing loci of the idempotent global functions, so a scheme whose ring of global functions
is a local ring is connected.

## Main results

* `AlgebraicGeometry.connectedSpace_of_bijective_appTop`: a scheme over `Spec R`, with `R` local,
  whose ring of global functions is `R` is connected.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing Topology TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `R` be a local ring and `f : Y ⟶ Spec R` a morphism of schemes such that `R → Γ(Y, 𝒪_Y)` is
bijective. Then `Y` is connected, and in particular nonempty. -/
theorem connectedSpace_of_bijective_appTop {R : CommRingCat.{u}} [IsLocalRing R] {Y : Scheme.{u}}
    (f : Y ⟶ Spec R) (hbij : Function.Bijective ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom) :
    ConnectedSpace Y := by
  have hne : Nonempty Y := by
    by_contra hne
    have : IsEmpty Y := not_nonempty_iff.mp hne
    have htop : (⊤ : Y.Opens) = ⊥ := by
      ext y
      exact isEmptyElim y
    have : Subsingleton Γ(Y, ⊤) := by
      rw [htop]
      infer_instance
    exact one_ne_zero (hbij.1 (Subsingleton.elim (((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom 1)
      (((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom 0)))
  rw [connectedSpace_iff_clopen]
  refine ⟨hne, fun U hU ↦ ?_⟩
  obtain ⟨e, he, hUe⟩ := Scheme.exists_isIdempotentElem_basicOpen_eq U hU
  obtain ⟨a, rfl⟩ := hbij.2 e
  have ha : IsIdempotentElem a := hbij.1 (by rw [map_mul]; exact he)
  rcases IsLocalRing.isIdempotentElem_eq_zero_or_one ha with rfl | rfl
  · exact Or.inl (by simp [← hUe])
  · exact Or.inr (by simp [← hUe])

end AlgebraicGeometry
