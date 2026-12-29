/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/EmbeddedResolution/NormalPosition/LocalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Divisors.Transform.FlatBaseChange
public import SchemeTheory.Divisors.Transform.InverseImageCentre
public import Mathlib.Tactic.TFAE
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Proper
public import SchemeTheory.Divisors.Transform.Birational
public import SchemeTheory.Varieties.CurveLocalRing.EffectiveCartier
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Cohomology.InjectiveQcoh.SectionExtension
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.CohomologyOfSchemes.AffineMorphismEuler.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ResidueField
public import SchemeTheory.PicardSchemesOfCurves.Curves.GenusCurve.Basic
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.AlgebraicCurves.GenusCurve.CohomologyComparison
public import SchemeTheory.Varieties.EulerCharAdditivity.Basic
public import SchemeTheory.Schemes.QuasiCoherent.PushforwardAffine
public import SchemeTheory.Varieties.EulerChar.CohomologyComparison
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Abelian
public import SchemeTheory.Varieties.Cohomology.ZeroDimensionalSupport.Vanishing
public import SchemeTheory.Varieties.BirationalCurveFinite.Basic
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.EulerCharVanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.FiberRank.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import SchemeTheory.PropertiesOfSchemes.StalkSupport
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkComplexIso
public import Preliminaries.CohomologyOfSheaves.ProjectionFormula.Locality
public import SchemeTheory.Varieties.TensorEulerZeroDim.FiniteRank
public import SchemeTheory.Varieties.CurveEulerBridge.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.ShortExact
public import SchemeTheory.Varieties.TwistedSheaf.EmptySupport
public import SchemeTheory.Varieties.EulerChar.ProperVanishing
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.AlgebraicCurves.VanishingResults.DualizingExtension
public import SchemeTheory.CohomologyOfSchemes.FiniteSurjectiveCoherentSupport.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import Mathlib.CategoryTheory.MorphismProperty.Concrete
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Nakayama
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.UniversalProperty
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import SchemeTheory.Varieties.PicSurjectiveFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Finiteness
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.AlgebraicCurves.VanishingResults.GlobalSectionsGeneration
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.Dominant
public import SchemeTheory.Varieties.Geometric.BirationalIsomorphismLocusCodimensionZero
public import SchemeTheory.Varieties.GeometricFieldChange.QuasiFiniteCodimensionOne
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.RingedSite
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPow
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleBraidingSelf
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Ample.DescentStep
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Mathlib.Data.Int.Init
public import Preliminaries.SheavesOfModules.Ample.AmpleCriteria
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced
public import SchemeTheory.CohomologyOfSchemes.ProjTwistFunctor.Projective
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.AmpleLocalGeneration.FromExtension
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorPowerTensor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import SchemeTheory.ConstructionsOfSchemes.TwistFlatness.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistFlatness.Polynomial
public import Preliminaries.SheavesOfModules.SectionProduct.MonoidalRightUnitorCompare
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.MonoidalUnitBridge
public import SchemeTheory.PropertiesOfSchemes.TensorSectionNonvanishing.Basic
public import SchemeTheory.Varieties.EulerChar.HilbertPolynomialNumerical
public import Mathlib.FieldTheory.RatFunc.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Vanishing
public import Preliminaries.CohomologyOfSheaves.LeraySectionsCollapse.Basic
public import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineMorphismCohomology.Collapse
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.Basic
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.FieldExtension
public import Preliminaries.ModulesOnSites.Sheaf.TensorConstructionsAgree
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.Quasicoherent
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicSectionPullback
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPullback
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.Schemes.FibreResidueField
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicCascade.Quasicoherent
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Regular.SMul
public import SchemeTheory.Divisors.AssociatedPoints.AffineLocalization
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Sheaves.CommRingCat
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import SchemeTheory.Divisors.Meromorphic.MeromorphicSections
public import Mathlib.RingTheory.Localization.BaseChange
public import SchemeTheory.Divisors.MeromorphicStalk.ModuleStalk
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsSheafification
public import Preliminaries.ModulesOnSites.DifferentialsComparisonMap
public import SchemeTheory.ChowHomologyAndChernClasses.ChernCap42.DivisorOfSection
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalence.FlatPullbackPrincipalDivisor
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.GenericFibre
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.Divisors.ProjIdealSheaf.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjNoetherian.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.TwistTrivialization
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistSection.Basic
public import SchemeTheory.Divisors.AssociatedPointsMono.Basic
public import SchemeTheory.Varieties.ProjectiveSpace.HyperplaneTwistSequence
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjModelStructureMap.TwistTransport
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Away
public import SchemeTheory.CohomologyOfSchemes.ProjSaturation.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartGamma
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceOfModule
public import Preliminaries.CommutativeAlgebra.SymmetricPower.Presentation
public import SchemeTheory.ConstructionsOfSchemes.Limits.ProjGradedSurjection01N0
public import SchemeTheory.ConstructionsOfSchemes.ProjQuotientChartIdeal.Basic
public import SchemeTheory.Divisors.ProjSaturation.IdealOfClosedSubscheme
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Assembly
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistSectionRing
public import SchemeTheory.PropertiesOfSchemes.ProjPolyChart.Cover
public import SchemeTheory.CohomologyOfSchemes.ChartSectionsComparison
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyMonomial
public import Mathlib.LinearAlgebra.Basis.Basic
public import SchemeTheory.DeRhamCohomology.ProjEulerSequence.StructureMorphism
public import Preliminaries.CommutativeAlgebra.SymmetricPower.FreePresentation
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualBijective
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.Varieties.Curve.Defs
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.Divisors.AssociatedPoints.Embedded
public import SchemeTheory.Divisors.AssociatedPoints.EmbeddedCharacterization
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import SchemeTheory.Divisors.EffectiveCartier.Sum
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.IdealSheafSections
public import Mathlib.Topology.GDelta.Basic
public import SchemeTheory.Divisors.EffectiveCartier.CodimensionOne
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageQuasicoherent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import SchemeTheory.MorphismsOfSchemes.Birational.IsoOverDenseOpen
public import SchemeTheory.MorphismsOfSchemes.Birational.Stability
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
public import SchemeTheory.MorphismsOfSchemes.Integral.Dimension
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.MorphismsOfSchemes.NormalizationBirational.Basic
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import SchemeTheory.Divisors.ClassifyingMorphism
public import SchemeTheory.Divisors.IsomorphismOffCenter.Basic
public import SchemeTheory.Divisors.ReesAlgebra.AffineCharts
public import SchemeTheory.Divisors.ReesAlgebra.BlowUp
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.Divisors.Transform.GenericPoints
public import SchemeTheory.Divisors.Transform.Reduced
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionDominant
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.SchemeTheoreticImage
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.Topology.Irreducible
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.MorphismsOfSchemes.Normalization.Relative
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.ConstructionsOfSchemes.SigmaPoints
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Fibre
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.MorphismsOfSchemes.Normalization.FlatCodimensionZero
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.FiniteType
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Reduction
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.UniversalProperty
public import SchemeTheory.Divisors.ExceptionalCartier
public import SchemeTheory.Divisors.IsoOffCentre
public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.FibrePoints
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import Mathlib.Data.List.TFAE
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import SchemeTheory.ResolutionOfSurfaces.ResolutionOfSurfaces.QuadraticTransformations.PointBlowupChain
public import SchemeTheory.Varieties.Geometric.BirationalIsomorphismLocus
public import SchemeTheory.Varieties.Geometric.BirationalIsomorphismLocusDVR
public import Preliminaries.CommutativeAlgebra.KrullDimension.GoingUpGoingDown
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.Varieties.FindingAffineOpens.OpenImmersionCriterion
public import Preliminaries.Topology.Irreducible.GenericPoints
public import SchemeTheory.Divisors.CodimensionOneDivisor.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.EffectiveCartier.StalkwiseRegular
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericBaseChange
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import SchemeTheory.MorphismsOfSchemes.Normalization.Japanese
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Devissage
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import Preliminaries.Topology.Noetherian.QuasiCompactLocally
public import Preliminaries.Topology.Dimension.DimensionLEOne
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import SchemeTheory.Divisors.UniversalProperty
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.Divisors.LocallyPrincipalComplementAffine
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Length
public import Mathlib.Topology.KrullDimension
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.DenseOpen
public import SchemeTheory.Divisors.AlgebraicGeometry.StrictTransform.Basic
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic

public import Mathlib.RingTheory.Ideal.Colon
public import SchemeTheory.Divisors.EffectiveCartier.Difference
public import SchemeTheory.Divisors.IdealSheafColon


/-!
# Integral effective Cartier divisors on a surface: local dimensions

Let `W` be a locally Noetherian scheme of dimension two and let `Y ⊆ W` be an integral closed
subscheme which is an effective Cartier divisor, with generic point `ξ`. The local ring of `W`
at `ξ` has dimension one (Krull's principal ideal theorem), so every other point of `Y` has a
two-dimensional local ring and is a closed point of `W`, and `Y` itself has dimension at most
one. Two distinct such divisors meet in a finite set of closed points.

## Implementation notes

Points of a scheme carry the specialization preorder, in which `x ≤ y` means that `y`
specializes to `x`, so generic points are maximal. The dimension of the local ring at `x` is the
coheight of `x` (`AlgebraicGeometry.ringKrullDim_stalk_eq_coheight`), and the dimension of the
scheme is the Krull dimension of this preorder. All arguments below are comparisons of heights
and coheights along the chain `x < ξ`.

## References

* [Stacks Project, Tag 0BCN](https://stacks.math.columbia.edu/tag/0BCN)
* [Stacks Project, Tag 0BIC](https://stacks.math.columbia.edu/tag/0BIC)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace DCAG.Divisors

universe u

namespace DCAG.ResolutionOfSurfaces

variable {W : Scheme.{u}}

/-! ### The generic point of an integral closed subscheme -/

/-- The dimension of a scheme is the Krull dimension of its specialization order. -/
private theorem topologicalKrullDim_eq_krullDim (X : Scheme.{u}) :
    topologicalKrullDim X = Order.krullDim X := by
  let _ : PartialOrder X := specializationOrder X
  exact Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))

end DCAG.ResolutionOfSurfaces

end
