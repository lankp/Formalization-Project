/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformFiniteFlatNearClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPartRepresentable
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.EtaleCompactificationProperExtension
public import Mathlib.Data.List.TFAE
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCover
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartSquares
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.EtaleAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.Germ.InducedProperty
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPointOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Etale
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Unramified
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Unramified.Locus
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Unramified.LocalRing
public import SchemeTheory.MorphismsOfSchemes.Unramified.Local
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Unramified.Basic
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.EtaleSplitQuasiFinitePart
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatComposition
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.EtaleSplitQuasiFiniteReduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ImmersionSchemeTheoreticallyDenseOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticDensity.OpenSubspaceCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticDensity.Density
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorIndependenceEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtalePointwiseCriterion
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FlatteningFiniteTypeMorphismByBlowup
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.RelativelyPureModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupDominating
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupSeparationLocal
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoproductQuasiCompactMorphism
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoproductSeparated
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoproductZariskiCover
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.CoproductFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactZariskiLocalTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupSecondCentreChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationCancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSumPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteMorphismSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseOpenSchemeLocus
public import SchemeTheory.PropertiesOfSchemes.FiniteSubalgebra.SmallSystem
public import Preliminaries.Categories.FilteredCardIndex.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Presentable.Finite
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.QuasicoherentSquare
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Finiteness
public import SchemeTheory.PropertiesOfSchemes.FiniteAlgebraLimitPresentation.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.Logic.Small.Basic
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import SchemeTheory.MorphismsOfSchemes.RelativeSpec.FilteredLimit
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.Tactic.TFAE
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.RingHom.Finite
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import SchemeTheory.MoreOnMorphisms.QuasiFiniteSlices
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.LimitsOfSchemes.Descending.InfiniteProducts
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Normalization
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasicoherentSubobjectGluing.FiniteTypeCover
public import SchemeTheory.MoreOnMorphisms.Topologies.Fppf.LocallyQuasiFiniteRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.CategoryTheory.Functor.Flat
public import SchemeTheory.TopologiesOnSchemes.BigSites.LeftKanExtensionExactness
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallToBigTopos
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Pullback
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSpacePresentedSections
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PointsAndCoverings.ChangeOfBaseScheme
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.RightExactGlobalSectionsSeparated
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallEtaleRelocalize
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartSeparatedFinitePoints
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.SectionsEpi
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyCollapse
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageSectionsOverChart
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitSituation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeTfae
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsRightExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.PointsOfFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SeparatedAffineBase
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCoveringSet
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SpecGlobalFunctions
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ZariskiMainTheoremQuasiFinite
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyDegreeZero
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ConormalAlgebraDegreeZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealBijection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import SchemeTheory.TopologiesOnSchemes.CartesianOfGlobalPresentation
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyPullback
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsTerminalChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardExactSequence
public import Mathlib
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.SetTheory.Monomorphism
public import Preliminaries.SetTheory.Pullback
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import SchemeTheory.GroupoidSchemes.Spaces.EquivalenceRelations
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteLocalSurjectivity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.AlgebraicGeometry.Spaces.Decent.ClosedPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionSurjectiveOnPointsIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactEtaleLocalTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ZariskiMainTheoremGeneral
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.VanishingCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartFinitePoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ZariskiLocallyQuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NormalizationInUniversalProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationComposition
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.QuasiAffineClosedInFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Quot.PolarizedFamiliesForget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.MinimalDegreeFibreBound
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Isomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineBaseChangeLocal
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedQuasiFiniteEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralSchemeCoverDenseCompactification
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoproductChowCover
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SmallSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionCriteria
public import Preliminaries.Categories.Pullback
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Thickenings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.GroupoidSchemes.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.TensorProduct.Quotient
public import SchemeTheory.ConstructionsOfSchemes.RelativeDifferentialStalk.PullbackMono
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresSchemes
public import SchemeTheory.MoreOnMorphisms.Morphisms.FibreDimension.DegreeStratification
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AffineTarget
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFiniteUniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeProper
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibresOpenCover
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Diagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleImageSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSeparated
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ClosedStratumChart
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeClosedStratification
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IntegralSchemeCoverGraphSplitting
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineOfUniversallyClosedSurjection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.QuasiAffineAndImmersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Groupoids.FiniteFlatQuotient.FppfQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientCharts
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.MonomorphicFieldRepresentative
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation.Surjective
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SchematicLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusOnCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.UnramifiedMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Surjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfae
public import Preliminaries.Categories.PullbackCancelMono
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Morphisms.RelativeDimensionDenseOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionCoverRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceDescent
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalDenseOpenIso
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocusDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenImmersionSubspaceImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceOfRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DimensionEtaleInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedSchematicLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RationalMapDomainOfDefinition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPointSetDecomposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteUnionRepresentable
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.SeparatedClosed
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FiniteOverDenseOpenSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedSubset
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SectionSpaceFinitePart
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.WeilDivisor
public import Mathlib.Order.Zorn
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Irreducible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPointEtaleLift
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Morphisms.FiniteDenseOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.CompositeChartData
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SectionOpenImmersion
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CohenMacaulay.EtaleCharts
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CohenMacaulay.Source
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.FilteredColimits
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Mathlib.Algebra.Lie.OfAssociative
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.ZariskisMainTheorem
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.Topology.Dimension.Krull
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedIdealSheafOfClosedSet
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationCancellation
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformFunctoriality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StrictTransformIsoNearClosure
import all AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ProperFiniteLocallyFreeOverOpenBlowup

/-!
# Finite flat étale local rings near the closure of an étale part

Let `S` be a scheme, let `f : X ⟶ Y` be a proper morphism of quasi-compact and quasi-separated
algebraic spaces over `S`, let `V ⊆ Y` be a quasi-compact open subspace with inverse image
`U = f⁻¹(V)`, and let `A ⊆ U` and `Bc ⊆ V` be closed subspaces such that `f` restricts to an
isomorphism `A ≅ Bc` and is étale at every point of `A`.  Stacks 0F48 produces a `V`-admissible
blowup `Y' ⟶ Y` such that the strict transform `f' : X' ⟶ Y'` of `f` has the following property
at every geometric point `ā` of the closure of `|A|` in `|X'|`: there is a quotient
`𝒪_{X', ā} ⟶ 𝒪` onto a local ring such that `𝒪_{Y', f'(ā)} ⟶ 𝒪` is finite and flat.  The ring
`𝒪` is the étale local ring of a further algebraic space `E` at a geometric point over `ā`,
where `E ⟶ Y'` is flat, of finite presentation and quasi-finite there.

## Main results

* `AlgebraicGeometry.Space.exists_isAdmissibleBlowup_isFlat_cover_closure`: the space form of
  the construction, a morphism `p₀ : E ⟶ X'` with `p₀ ≫ f'` flat whose image contains the
  closure of `|A|`; this is the form Stacks 0F4B uses.
* `AlgebraicGeometry.Space.isQuasiFiniteAt_of_mem_closure_of_isFlat`: a flat morphism locally
  of finite presentation which is quasi-finite over an open is quasi-finite over its closure.
* `AlgebraicGeometry.Space.isOpen_setOf_isEtaleAt`: the étale locus is open.

## Implementation notes

The proof is the source's, with three changes.  Let `T' ⊆ |U|` be the non-étale locus, a closed set
disjoint from `|A|`.  The first change is that the set `T'c` below is also made to contain
`T'' = |f⁻¹(Bc)| ∖ |A|`.  This set is closed in `|U|`: `f⁻¹(Bc) ⟶ Bc` is étale at the points of
`A`, and the composite `Bc ≅ A ⊆ f⁻¹(Bc)` is a section of it, so `A` is open in `f⁻¹(Bc)`; this is
the only use of the isomorphism `A ≅ Bc`.  There are disjoint constructible closed sets `Tc ⊇ |A|`
and `T'c ⊇ T' ∪ T''` in the spectral space `|U|`, and Stacks 0F46 gives a `U`-admissible blowup
`X₁ ⟶ X` in which their closures `K, K'` are disjoint.  The source works over `X₁ ∖ K'`, which need
not be quasi-compact; here `X₁₀` is a quasi-compact open with `K ⊆ X₁₀ ⊆ X₁ ∖ K'`, as in the proof
of Stacks 0F47.  The morphism `g : X₁₀ ⟶ Y` is of finite type, and it is étale over `V`, since
there `X₁₀` lies over `U ∖ T'`; so Stacks 087E applies to it directly and gives a `V`-admissible
blowup `Y' ⟶ Y` such that the strict transform `F₀ : E = X'₁₀ ⟶ Y'` of `g` is flat and of finite
presentation.

The source then cites Stacks 0878 for quasi-finiteness of `F₀`, which needs the inverse image `V'`
of `V` to be dense in `Y'`; it need not be.  Here 0878 is applied after base change to a closed
subspace of `Y'` with underlying set the closure of `|V'|`, in which the trace of `V'` is dense,
and gives quasi-finiteness of `F₀` at every point over that closure
(`AlgebraicGeometry.Space.isQuasiFiniteAt_of_mem_closure_of_isFlat`).

A point of the closure of `|A|` in `|X'|` is the image of a point of the strict transform `X'₁` of
`X₁ ⟶ Y` in the closure of the part over `Tc`, the morphism `X'₁ ⟶ X'` being proper; such a point
lies over `K ⊆ X₁₀`, hence comes from `X'₁₀`, which is the inverse image of `X'₁` over `X₁₀`
(Stacks 0863), and lies over the closure of `|V'|`.  There `X'₁₀ ⟶ X'` is quasi-finite, so the
geometric point lifts (`AlgebraicGeometry.Space.exists_geometricPoint_lift_of_isQuasiFiniteAt`),
and at the lift the map of étale local rings of `F₀` is finite (Stacks 05WR, in the form
`AlgebraicGeometry.Space.finite_etaleLocalRingMap_of_isQuasiFiniteAt`) and flat.

Finally, the source takes `𝒪` to be the étale local ring of `X₁` at a lift of `ā` and does not
say why `𝒪_{X', ā} ⟶ 𝒪` is surjective; this is where `T''` is used.  Over `V` the points of
`X₁₀` over `Bc` lie over `|f⁻¹(Bc)| ∖ T'' = |A|`, and `X₁₀ ⟶ X` is a monomorphism over `U`, so
`E ×_{Y'} Bc ⟶ Bc` factors as a monomorphism into the open `A` of `f⁻¹(Bc)` followed by
`A ≅ Bc`, and is a monomorphism.  The flat, separated morphism `F₀`, locally of finite
presentation, is then étale over the closure of `|Bc|` in `|Y'|`
(`AlgebraicGeometry.Space.isEtaleAt_of_mono_pullback_snd`), which contains `f'(ā)`.  Hence
`𝒪_{Y', f'(ā)} ⟶ 𝒪` is bijective
(`AlgebraicGeometry.Space.bijective_etaleLocalRingMap_of_isEtaleAt`), and as it factors through
`𝒪_{X', ā} ⟶ 𝒪`, the latter is surjective.

## References

* [Stacks Project, Tag 0F48](https://stacks.math.columbia.edu/tag/0F48)
* [Stacks Project, Tag 0F4B](https://stacks.math.columbia.edu/tag/0F4B)
* [Stacks Project, Tag 087E](https://stacks.math.columbia.edu/tag/087E)
* [Stacks Project, Tag 0878](https://stacks.math.columbia.edu/tag/0878)
* [Stacks Project, Tag 0863](https://stacks.math.columbia.edu/tag/0863)
* [Stacks Project, Tag 05WR](https://stacks.math.columbia.edu/tag/05WR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The étale locus -/

/-- **The étale locus of a morphism is open.** -/
theorem isOpen_setOf_isEtaleAt {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) :
    IsOpen {x : points B S hS X | IsEtaleAt B S hS f x} := by
  refine isOpen_iff_forall_mem_open.2 fun x ⟨U, hU, x', hx', het⟩ => ?_
  refine ⟨Set.range (pointsMap B S hS U.toFunctor U.ι), ?_,
    isOpen_range_pointsMap_of_isOpenImmersion B S hS _ hU.2, ⟨x', hx'⟩⟩
  rintro _ ⟨y', rfl⟩
  exact ⟨U, hU, y', rfl, het⟩

/-- **Étaleness at a point is preserved by precomposition with an étale morphism.** -/
theorem isEtaleAt_comp_of_isEtale {N X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hN : IsAlgebraicSpace B S hS N) (hX : IsAlgebraicSpace B S hS X) (ψ : N ⟶ X)
    (hψ : IsEtale B S hS ψ) (f : X ⟶ Y) (n : points B S hS N)
    (h : IsEtaleAt B S hS f (pointsMap B S hS N ψ n)) :
    IsEtaleAt B S hS (ψ ≫ f) n := by
  obtain ⟨U, hU, x', hx', het⟩ := h
  have hN' : IsOpenSubspace B S hS (U.preimage ψ) := isOpenSubspace_preimage B S hS ψ U hX hN hU
  obtain ⟨n', hn'⟩ : n ∈ Set.range (pointsMap B S hS _ (U.preimage ψ).ι) := by
    rw [range_pointsMap_preimage_ι]
    exact ⟨x', hx'⟩
  refine ⟨U.preimage ψ, hN', n', hn', ?_⟩
  rw [← Category.assoc, ← Subfunctor.fromPreimage_ι U ψ, Category.assoc]
  exact isEtale_comp B S hS (isEtale_fromPreimage_of_isOpenSubspace hN hX ψ hψ U hU) het

/-- **A blowup is étale over an open subspace missing its centre**, read on morphisms into the
inverse image of that open: an étale morphism `ν : N ⟶ X₁` landing in `c₁⁻¹(U)` stays étale
after composing with the blowup `c₁ : X₁ ⟶ X`, since `c₁⁻¹(U) ⟶ U` is an isomorphism
(Stacks 085T). -/
theorem isEtale_comp_of_range_le_preimage {X X₁ : AlgebraicSpaces B S hS}
    {Zc : ClosedSubspaces B S hS X.1} {c₁ : X₁ ⟶ X} (hb : IsBlowupAlong B S hS Zc c₁)
    (U : OpenSubspaces B S hS X.1)
    (hUZ : Disjoint (subspacePointSet B S hS X.1 U.1) (subspacePointSet B S hS X.1 Zc.1))
    {N : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (ν : N ⟶ X₁.1) (hν : IsEtale B S hS ν)
    (hrange : Subfunctor.range ν ≤ U.1.preimage c₁.hom) : IsEtale B S hS (ν ≫ c₁.hom) := by
  set C := openComplementOfClosedSubspace B S hS X Zc
  have hUC : U.1 ≤ C.1 := le_openComplementOfClosedSubspace Zc U hUZ
  have hle : Subfunctor.range ν ≤ C.1.preimage c₁.hom :=
    hrange.trans fun _ _ hx => hUC _ hx
  have := isIso_fromPreimage_openComplement hb
  have hν' : ν = Subfunctor.lift ν hle ≫ (C.1.preimage c₁.hom).ι := (Subfunctor.lift_ι ν hle).symm
  have hlift : IsEtale B S hS (Subfunctor.lift ν hle) :=
    isEtale_of_comp_mono B S hS _ (C.1.preimage c₁.hom).ι (hν' ▸ hν)
  rw [hν', Category.assoc, ← Subfunctor.fromPreimage_ι]
  exact isEtale_comp B S hS hlift (isEtale_comp B S hS (isEtale_of_isIso B S hS _)
    (isEtale_ι_of_isOpenSubspace C.2))

/-- **A blowup is a monomorphism over an open subspace missing its centre**: two morphisms into
the blowup `c₁ : X₁ ⟶ X` which agree after composing with `c₁` and land over `U` are equal, since
`c₁⁻¹(U) ⟶ U` is an isomorphism (Stacks 085T). -/
theorem eq_of_comp_eq_of_range_le_preimage {X X₁ : AlgebraicSpaces B S hS}
    {Zc : ClosedSubspaces B S hS X.1} {c₁ : X₁ ⟶ X} (hb : IsBlowupAlong B S hS Zc c₁)
    (U : OpenSubspaces B S hS X.1)
    (hUZ : Disjoint (subspacePointSet B S hS X.1 U.1) (subspacePointSet B S hS X.1 Zc.1))
    {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (w w' : T ⟶ X₁.1) (h : w ≫ c₁.hom = w' ≫ c₁.hom)
    (hrange : Subfunctor.range (w ≫ c₁.hom) ≤ U.1) : w = w' := by
  set C := openComplementOfClosedSubspace B S hS X Zc
  have hUC : U.1 ≤ C.1 := le_openComplementOfClosedSubspace Zc U hUZ
  have := isIso_fromPreimage_openComplement hb
  have hle : ∀ k : T ⟶ X₁.1, Subfunctor.range (k ≫ c₁.hom) ≤ U.1 →
      Subfunctor.range k ≤ C.1.preimage c₁.hom := by
    rintro k hk T' _ ⟨y, rfl⟩
    exact hUC _ (hk _ ⟨y, rfl⟩)
  have hw := hle w hrange
  have hw' := hle w' (h ▸ hrange)
  have hlift : Subfunctor.lift w hw = Subfunctor.lift w' hw' := by
    have : Mono (C.1.fromPreimage c₁.hom ≫ C.1.ι) :=
      @mono_comp _ _ _ _ _ _ (IsIso.mono_of_iso _) _ inferInstance
    refine (cancel_mono (C.1.fromPreimage c₁.hom ≫ C.1.ι)).1 ?_
    rw [Subfunctor.fromPreimage_ι, ← Category.assoc, ← Category.assoc, Subfunctor.lift_ι,
      Subfunctor.lift_ι, h]
  rw [← Subfunctor.lift_ι w hw, ← Subfunctor.lift_ι w' hw', hlift]

/-! ### Quasi-finiteness over the closure of a dense open -/

/-- **A flat morphism locally of finite presentation which is quasi-finite over an open is
quasi-finite over the closure of that open.**  Let `f : X ⟶ Y` be flat and locally of finite
presentation and let `V ⊆ Y` be an open subspace such that `f` is quasi-finite at every point
of `X` over `|V|`.  Then `f` is quasi-finite at every point of `X` over the closure of `|V|`.

Base change to a closed subspace `Z` of `Y` with `|Z|` the closure of `|V|`: there `|V| ∩ |Z|`
is dense, the base change is quasi-finite over it, hence of relative dimension `≤ 0` over all of
`Z` by Stacks 0878, `AlgebraicGeometry.Space.relativeDimensionLE_of_dense_open`, and
quasi-finiteness descends from the base change. -/
theorem isQuasiFiniteAt_of_mem_closure_of_isFlat {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hflat : IsFlat B S hS f.hom) (hlfp : IsLocallyOfFinitePresentation B S hS f.hom)
    (V : OpenSubspaces B S hS Y.1)
    (hqf : ∀ x : points B S hS X.1, pointsMap B S hS _ f.hom x ∈
      subspacePointSet B S hS Y.1 V.1 → IsQuasiFiniteAt B S hS f.hom x)
    (x : points B S hS X.1)
    (hx : pointsMap B S hS _ f.hom x ∈ closure (subspacePointSet B S hS Y.1 V.1)) :
    IsQuasiFiniteAt B S hS f.hom x := by
  have hlft : IsLocallyOfFiniteType B S hS f.hom :=
    isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hlfp
  obtain ⟨Z, ⟨hZcl, hZpts, -⟩, -⟩ := existsUnique_reducedClosedSubspace' B S hS Y.2
    (closure (subspacePointSet B S hS Y.1 V.1)) isClosed_closure
  set Zs : AlgebraicSpaces B S hS := ⟨Z.toFunctor, hZcl.1⟩
  set ιZ : Zs ⟶ Y := ObjectProperty.homMk Z.ι
  have sqA := AlgebraicSpaces.isPullback_fiberProduct B S hS f ιZ
  have sq : IsPullback (pullback.snd f.hom Z.ι) (pullback.fst f.hom Z.ι) Z.ι f.hom :=
    (IsPullback.of_hasPullback f.hom Z.ι).flip
  set P := AlgebraicSpaces.fiberProduct B S hS f ιZ
  set F := pullback.snd f.hom Z.ι with hF
  have hFflat : IsFlat B S hS F := by
    have _ := isFlat_isStableUnderBaseChange B S hS
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := fun ⦃F G : AlgebraicSpaces B S hS⦄ (k : F ⟶ G) ↦ IsFlat B S hS k.hom) sqA hflat
  have hFlfp : IsLocallyOfFinitePresentation B S hS F := by
    have _ := isLocallyOfFinitePresentation_isStableUnderBaseChange B S hS
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := fun ⦃F G : AlgebraicSpaces B S hS⦄ (k : F ⟶ G) ↦
        IsLocallyOfFinitePresentation B S hS k.hom) sqA hlfp
  have hFlft : IsLocallyOfFiniteType B S hS F :=
    isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hFlfp
  -- the open `W = V ∩ Z` of `Z`, which is dense
  set W := V.1.preimage Z.ι
  have hWo : IsOpenSubspace B S hS W := isOpenSubspace_preimage B S hS Z.ι V.1 Y.2 hZcl.1 V.2
  have hWdense : Dense (Set.range (pointsMap B S hS W.toFunctor W.ι)) := by
    have hind := isInducing_pointsMap_of_isImmersion B S hS Y.2 Z.ι
      (isImmersion_of_isClosedImmersion B S hS hZcl.2)
    rw [range_pointsMap_preimage_ι, dense_iff_closure_eq, hind.closure_eq_preimage_closure_image,
      Set.image_preimage_eq_inter_range, hZpts,
      Set.inter_eq_left.2 (subset_closure : subspacePointSet B S hS Y.1 V.1 ⊆ _)]
    exact Set.preimage_eq_univ_iff.2 (by rw [hZpts])
  -- the base change is quasi-finite over `W`
  have hdim : HasRelativeDimensionLE 0 B S hS (pullback.snd F W.ι) := by
    intro w
    refine ⟨0, le_rfl, ?_⟩
    have sq₂ : IsPullback (pullback.snd F W.ι) (pullback.fst F W.ι) W.ι F :=
      (IsPullback.of_hasPullback F W.ι).flip
    have hsndlft : IsLocallyOfFiniteType B S hS (pullback.snd F W.ι) :=
      IsLocallyOfFiniteType.of_isPullback B S hS sq₂ P.2 hZcl.1 hFlft
    have hP₂ : IsAlgebraicSpace B S hS (pullback F W.ι) :=
      isAlgebraicSpace_pullback B S hS F W.ι P.2 hWo.1 hZcl.1
    rw [Nat.cast_zero, ← isQuasiFiniteAt_iff_hasRelativeDimensionAt_zero B S hS hP₂ hWo.1 _ hsndlft,
      isQuasiFiniteAt_iff_of_isPullback B S hS sq₂ P.2 hZcl.1 hWo.1 hFlft,
      isQuasiFiniteAt_iff_of_isPullback B S hS sq X.2 Y.2 hZcl.1 hlft]
    apply hqf
    rw [← pointsMap_comp_apply, pullback.condition, pointsMap_comp_apply,
      ← pointsMap_comp_apply _ _ _ (pullback.fst F W.ι), ← hF, pullback.condition,
      pointsMap_comp_apply, ← pointsMap_comp_apply, ← Subfunctor.fromPreimage_ι V.1 Z.ι,
      pointsMap_comp_apply]
    exact Set.mem_range_self _
  have hFdim := relativeDimensionLE_of_dense_open B S hS P.2 hZcl.1 F W hWo hWdense hFflat
    hFlft 0 hdim (Or.inl hFlfp)
  have hFlqf := isLocallyQuasiFinite_of_hasRelativeDimensionLE_zero B S hS F hFlft hFdim
  obtain ⟨z, hz⟩ : pointsMap B S hS _ f.hom x ∈ Set.range (pointsMap B S hS Z.toFunctor Z.ι) := by
    rwa [hZpts]
  obtain ⟨w, hw₁, -⟩ := exists_points_of_isPullback B S hS (IsPullback.of_hasPullback f.hom Z.ι)
    x z hz.symm
  have h : IsQuasiFiniteAt B S hS F w := isQuasiFiniteAt_of_isLocallyQuasiFinite B S hS P.2 hFlqf w
  rwa [isQuasiFiniteAt_iff_of_isPullback B S hS sq X.2 Y.2 hZcl.1 hlft, hw₁] at h

/-! ### Stacks 0F48 -/

/-- **Morphisms into a strict transform are determined by their two projections**, to the source
and to the blowup. -/
private theorem strictTransformSpace_hom_ext {X A A' : AlgebraicSpaces B S hS} (f : X ⟶ A)
    (b : A' ⟶ A) (E : Subfunctor A'.1) {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (w w' : T ⟶ (strictTransformSpace B S hS f b E).1)
    (hX : w ≫ (strictTransformSpaceι B S hS f b E ≫
      strictTransformPullbackToSource B S hS f b).hom = w' ≫
        (strictTransformSpaceι B S hS f b E ≫ strictTransformPullbackToSource B S hS f b).hom)
    (hA : w ≫ (strictTransformSpaceToBlowUp B S hS f b E).hom =
      w' ≫ (strictTransformSpaceToBlowUp B S hS f b E).hom) : w = w' := by
  have : Mono (strictTransformSpaceι B S hS f b E).hom :=
    inferInstanceAs (Mono (strictTransform B S hS f b E).1.ι)
  refine (cancel_mono (strictTransformSpaceι B S hS f b E).hom).1 (pullback.hom_ext ?_ ?_)
  · exact (Category.assoc _ _ _).trans (hX.trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans (hA.trans (Category.assoc _ _ _).symm)

/-- **The flat cover of Stacks 0F48.**  In the situation of
`AlgebraicGeometry.Space.exists_isAdmissibleBlowup_finite_flat_etaleLocalRing`, let moreover
`T'' ⊆ |U|` be a closed set disjoint from `|A|`.  There are a `V`-admissible blowup
`b : Y' ⟶ Y`, with centre `Yc`, and a morphism `p₀ : E ⟶ X'` into the strict transform
`f' : X' ⟶ Y'` of `f`, such that

* `p₀ ≫ f'` is flat, separated and locally of finite presentation,
* no point of `E` lies over `T''` in `X`,
* `p₀` is a monomorphism over `U`: two morphisms into `E` which agree after `p₀`, and whose
  composite to `X` lands in `U`, are equal,
* every point of the closure of the inverse image of `|A|` in `|X'|` is the image of a point of
  `E` at which `p₀ ≫ f'` is quasi-finite.

This is what the proof of Stacks 0F48 constructs: `E` is the strict transform of a quasi-compact
open `X₁₀` of a `U`-admissible blowup of `X` (see the module documentation).  Its flatness over
`Y'` is what Stacks 0F4B uses, with `T'' = ∅`. -/
theorem exists_isAdmissibleBlowup_isFlat_cover_closure
    (hZ : B.Contains (⊤_ Scheme.{u})) {X Y : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (f : X ⟶ Y) (hf : IsProper B S hS f.hom)
    (V : OpenSubspaces B S hS Y.1) (hVqc : IsQuasiCompactSpace B S hS V.1.toFunctor)
    (A : ClosedSubspaces B S hS (V.1.preimage f.hom).toFunctor)
    (het : ∀ a : points B S hS A.1.toFunctor,
      IsEtaleAt B S hS f.hom (pointsMap B S hS _ (A.1.ι ≫ (V.1.preimage f.hom).ι) a))
    (T'' : Set (points B S hS (V.1.preimage f.hom).toFunctor)) (hT'' : IsClosed T'')
    (hAT'' : Disjoint (Set.range (pointsMap B S hS _ A.1.ι)) T'') :
    ∃ (Y' : AlgebraicSpaces B S hS) (b : Y' ⟶ Y) (Yc : ClosedSubspaces B S hS Y.1),
      IsAdmissibleBlowup B S hS V b ∧ IsFinitePresentation B S hS Yc.1.ι ∧
        Disjoint (subspacePointSet B S hS Y.1 V.1) (subspacePointSet B S hS Y.1 Yc.1) ∧
          IsBlowupAlong B S hS Yc b ∧
            ∃ (E : AlgebraicSpaces B S hS)
              (p₀ : E ⟶ strictTransformSpace B S hS f b (Yc.1.preimage b.hom)),
              IsFlat B S hS (p₀.hom ≫
                (strictTransformSpaceToBlowUp B S hS f b (Yc.1.preimage b.hom)).hom) ∧
              IsLocallyOfFinitePresentation B S hS (p₀.hom ≫
                (strictTransformSpaceToBlowUp B S hS f b (Yc.1.preimage b.hom)).hom) ∧
              IsSeparated B S hS (p₀.hom ≫
                (strictTransformSpaceToBlowUp B S hS f b (Yc.1.preimage b.hom)).hom) ∧
              (∀ (e : points B S hS E.1) (u : points B S hS (V.1.preimage f.hom).toFunctor),
                pointsMap B S hS _ (V.1.preimage f.hom).ι u = pointsMap B S hS _ (p₀.hom ≫
                  (strictTransformSpaceι B S hS f b (Yc.1.preimage b.hom) ≫
                    strictTransformPullbackToSource B S hS f b).hom) e → u ∉ T'') ∧
              (∀ (T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (w w' : T ⟶ E.1),
                w ≫ p₀.hom = w' ≫ p₀.hom →
                Subfunctor.range (w ≫ p₀.hom ≫
                  (strictTransformSpaceι B S hS f b (Yc.1.preimage b.hom) ≫
                    strictTransformPullbackToSource B S hS f b).hom) ≤ V.1.preimage f.hom →
                w = w') ∧
              ∀ a ∈ closure (pointsMap B S hS _
                  (strictTransformSpaceι B S hS f b (Yc.1.preimage b.hom) ≫
                    strictTransformPullbackToSource B S hS f b).hom ⁻¹'
                  Set.range (pointsMap B S hS _ (A.1.ι ≫ (V.1.preimage f.hom).ι))),
                ∃ a₀ : points B S hS E.1, pointsMap B S hS _ p₀.hom a₀ = a ∧
                  IsQuasiFiniteAt B S hS (p₀.hom ≫
                    (strictTransformSpaceToBlowUp B S hS f b (Yc.1.preimage b.hom)).hom) a₀ := by
  classical
  let : HasSheafify (BigFppfOver.topology B S hS) (Type u) := hasSheafify_bigFppfOver B S hS
  -- the open `U = f⁻¹(V)` and its topology
  set U : OpenSubspaces B S hS X.1 :=
    ⟨V.1.preimage f.hom, isOpenSubspace_preimage B S hS f.hom V.1 Y.2 X.2 V.2⟩
  have hUqc : IsQuasiCompactSpace B S hS U.1.toFunctor :=
    isQuasiCompactSpace_preimage_of_isQuasiCompact B S hS Y.2 X.2 f.hom hf.2.1.2 V.2 hVqc
  have : CompactSpace (points B S hS U.1.toFunctor) :=
    compactSpace_points_of_isQuasiCompactSpace B S hS U.2.1 hUqc
  have hUemb : Topology.IsOpenEmbedding (pointsMap B S hS _ U.1.ι) :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_pointsMap B S hS _)
      (pointsMap_injective_of_mono B S hS _) (isOpenMap_pointsMap_of_isOpenImmersion B S hS _ U.2.2)
  have : QuasiSeparatedSpace (points B S hS X.1) :=
    quasiSeparatedSpace_points_of_isAbsolutelyQuasiSeparated B S hS X.1 X.2 hXqs
  have : QuasiSeparatedSpace (points B S hS U.1.toFunctor) := hUemb.quasiSeparatedSpace
  have : PrespectralSpace (points B S hS U.1.toFunctor) := prespectralSpace_points B S hS _ U.2.1
  -- the non-étale locus `T'` and the points of `A`
  set Eset := {x : points B S hS X.1 | IsEtaleAt B S hS f.hom x}
  set T' : Set (points B S hS U.1.toFunctor) := pointsMap B S hS _ U.1.ι ⁻¹' Esetᶜ
  have hT' : IsClosed T' :=
    (isOpen_setOf_isEtaleAt f.hom).isClosed_compl.preimage (continuous_pointsMap B S hS _)
  set AU := Set.range (pointsMap B S hS _ A.1.ι)
  have hAU : IsClosed AU := isClosed_range_pointsMap_of_isClosedImmersion B S hS U.2.1 _ A.2.2
  have hAT' : Disjoint AU T' := by
    rintro _ hsub hsub' _ hx
    obtain ⟨a, rfl⟩ := hsub hx
    exact hsub' hx (by
      change IsEtaleAt B S hS f.hom (pointsMap B S hS _ U.1.ι (pointsMap B S hS _ A.1.ι a))
      rw [← pointsMap_comp_apply]
      exact het a)
  obtain ⟨Tc, T'c, hTc, hT'c, hcTc, hcT'c, hAUTc, hT'T'c, hTcT'c⟩ :=
    Topology.exists_isConstructible_isClosed_supersets_of_disjoint hAU (hT'.union hT'')
      (hAT'.union_right hAT'')
  -- the blowup of `X` separating the closures
  obtain ⟨X₁, c₁, ⟨Z₁, hZ₁fp, hZ₁U, hc₁⟩, hsep⟩ :=
    exists_isAdmissibleBlowup_disjoint_closure hZ hXqc hXqs U hUqc Tc T'c hTc hT'c hcTc hcT'c
      hTcT'c
  have hc₁P := isProper_of_isBlowupAlong_of_isFinitePresentation B S hS Z₁ c₁ hZ₁fp hc₁
  obtain ⟨hX₁qc, hX₁qs⟩ :=
    isQuasiCompactSpace_and_isAbsolutelyQuasiSeparated_of_isBlowupAlong hZ hXqc hXqs hZ₁fp hc₁
  have : CompactSpace (points B S hS X₁.1) :=
    compactSpace_points_of_isQuasiCompactSpace B S hS X₁.2 hX₁qc
  have : QuasiSeparatedSpace (points B S hS X₁.1) :=
    quasiSeparatedSpace_points_of_isAbsolutelyQuasiSeparated B S hS X₁.1 X₁.2 hX₁qs
  have : PrespectralSpace (points B S hS X₁.1) := prespectralSpace_points B S hS _ X₁.2
  obtain ⟨G, hGc, hGo, hKG, hGK'⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    isClosed_closure.isCompact isClosed_closure.isOpen_compl
    (Set.subset_compl_iff_disjoint_right.2 hsep)
  set X₁₀s := openSubspaceOfPoints B S hS X₁.1 G
  have hX₁₀ : IsOpenSubspace B S hS X₁₀s := isOpenSubspace_openSubspaceOfPoints B S hS X₁.2 G hGo
  have hX₁₀pts : subspacePointSet B S hS X₁.1 X₁₀s = G :=
    range_pointsMap_ι_openSubspaceOfPoints B S hS G
  have hX₁₀qc : IsQuasiCompactSpace B S hS X₁₀s.toFunctor :=
    isQuasiCompactSpace_openSubspaceOfPoints hGo hGc
  set X₁₀ : AlgebraicSpaces B S hS := ⟨X₁₀s.toFunctor, hX₁₀.1⟩
  -- the morphism `g : X₁₀ ⟶ Y`
  set ι₀ : X₁₀ ⟶ X₁ := ObjectProperty.homMk X₁₀s.ι
  set g : X₁₀ ⟶ Y := ι₀ ≫ (c₁ ≫ f)
  have hc₁fP : IsProper B S hS (c₁.hom ≫ f.hom) :=
    isProper_comp B S hS X₁.2 X.2 Y.2 _ _ hc₁P hf
  have hιqc : IsQuasiCompact B S hS X₁₀s.ι :=
    (isQuasiCompact_iff_isQuasiCompactSpace_openSubspace B S hS hZ X₁ hX₁qc hX₁qs
      ⟨X₁₀s, hX₁₀⟩).2 hX₁₀qc
  have hgft : IsFiniteType B S hS g.hom :=
    isFiniteType_comp' B S hS _ _ X₁.2 Y.2
      ⟨isLocallyOfFiniteType_of_isEtale B S hS X₁.2 (isEtale_ι_of_isOpenSubspace hX₁₀), hιqc⟩
      hc₁fP.2.1
  have hgqs : IsQuasiSeparated B S hS g.hom :=
    isQuasiSeparated_comp B S hS hX₁₀.1 X₁.2 X₁₀s.ι _
      (isQuasiSeparated_of_mono B S hS _ inferInstance)
      (isQuasiSeparated_of_isSeparated B S hS hc₁fP.1)
  -- `g` is étale over `V`
  set N := V.1.preimage g.hom with hNdef
  have hN : IsOpenSubspace B S hS N := isOpenSubspace_preimage B S hS g.hom V.1 Y.2 hX₁₀.1 V.2
  set ψ : N.toFunctor ⟶ X.1 := N.ι ≫ X₁₀s.ι ≫ c₁.hom
  have hψ : IsEtale B S hS ψ := by
    refine isEtale_comp_of_range_le_preimage hc₁ U hZ₁U (N.ι ≫ X₁₀s.ι)
      (isEtale_comp B S hS (isEtale_ι_of_isOpenSubspace hN) (isEtale_ι_of_isOpenSubspace hX₁₀))
      ?_
    rintro T _ ⟨y, rfl⟩
    exact y.2
  have hψE : ∀ n : points B S hS N.toFunctor, pointsMap B S hS _ ψ n ∈ Eset := by
    intro n
    have hmG : pointsMap B S hS _ (N.ι ≫ X₁₀s.ι) n ∈ G := by
      rw [← hX₁₀pts, pointsMap_comp_apply]
      exact Set.mem_range_self _
    have hnU : pointsMap B S hS _ ψ n ∈ subspacePointSet B S hS X.1 U.1 := by
      change _ ∈ Set.range (pointsMap B S hS _ (V.1.preimage f.hom).ι)
      rw [range_pointsMap_preimage_ι, Set.mem_preimage, ← pointsMap_comp_apply]
      change pointsMap B S hS _ (N.ι ≫ g.hom) n ∈ _
      rw [← Subfunctor.fromPreimage_ι V.1 g.hom, pointsMap_comp_apply]
      exact Set.mem_range_self _
    obtain ⟨u, hu⟩ := hnU
    by_contra hnE
    refine hGK' hmG (subset_closure ⟨u, hT'T'c (Or.inl ?_), ?_⟩)
    · change pointsMap B S hS _ U.1.ι u ∈ Esetᶜ
      rw [hu]
      exact hnE
    · rw [hu]
      exact pointsMap_comp_apply B S hS (N.ι ≫ X₁₀s.ι) c₁.hom n
  have hNetale : IsEtale B S hS (V.1.fromPreimage g.hom) := by
    refine isEtale_of_comp_mono B S hS _ V.1.ι ?_
    rw [Subfunctor.fromPreimage_ι]
    exact isEtale_of_forall_isEtaleAt B S hS hN.1 Y.2 _ fun n =>
      isEtaleAt_comp_of_isEtale hN.1 X.2 ψ hψ f.hom n (hψE n)
  have hsnd : IsEtale B S hS (pullback.snd g.hom V.1.ι) := by
    have hsq := (Subfunctor.isPullback_preimage g.hom V.1).flip
    rw [← hsq.isoPullback_inv_snd]
    exact isEtale_comp B S hS (isEtale_of_isIso B S hS _) hNetale
  -- flattening by blowing up
  obtain ⟨Y', b, Yc, hYcfp, hYcV, hb, hF₀flat, hF₀fp⟩ :=
    exists_isBlowupAlong_isFlat_isFinitePresentation_strictTransformSpaceToBlowUp_of_isFiniteType
      hZ g V hYqc hYqs hVqc hgft hgqs (isFlat_of_isEtale B S hS hsnd)
      (isLocallyOfFinitePresentation_of_isEtale B S hS hsnd)
  refine ⟨Y', b, Yc, ⟨Yc, hYcfp, hYcV, hb⟩, hYcfp, hYcV, hb, ?_⟩
  -- the morphisms of strict transforms `ST(X₁₀) ⟶ ST(X₁) ⟶ ST(X)`
  obtain ⟨p₁, hp₁ι, hp₁S, hp₁B⟩ := exists_strictTransformSpace_map Yc hb f c₁
  obtain ⟨p₀₁, hp₀₁ι, hp₀₁S, hp₀₁B⟩ := exists_strictTransformSpace_map Yc hb (c₁ ≫ f) ι₀
  -- the composite `p₀ : ST(X₁₀) ⟶ ST(X)` and the lift of the geometric point
  set p₀ := p₀₁ ≫ p₁ with hp₀
  have hp₀F : p₀ ≫ strictTransformSpaceToBlowUp B S hS f b (preimageClosedSubspace b Yc).1 =
      strictTransformSpaceToBlowUp B S hS g b (preimageClosedSubspace b Yc).1 := by
    rw [hp₀, Category.assoc, hp₁B, hp₀₁B]
  have hp₀F' : p₀.hom ≫ (strictTransformSpaceToBlowUp B S hS f b
      (preimageClosedSubspace b Yc).1).hom =
      (strictTransformSpaceToBlowUp B S hS g b (preimageClosedSubspace b Yc).1).hom :=
    congrArg (fun k => k.hom) hp₀F
  -- `p₀` followed by the projection to `X` is the projection `ST(X₁₀) ⟶ X₁₀ ⊆ X₁ ⟶ X`
  have hp₀S : p₀.hom ≫ (strictTransformSpaceι B S hS f b (preimageClosedSubspace b Yc).1 ≫
      strictTransformPullbackToSource B S hS f b).hom =
      (strictTransformSpaceι B S hS g b (preimageClosedSubspace b Yc).1 ≫
        strictTransformPullbackToSource B S hS g b).hom ≫ X₁₀s.ι ≫ c₁.hom := by
    have h1 := hp₀₁S =≫ c₁
    simp only [Category.assoc] at h1
    have h : p₀ ≫ strictTransformSpaceι B S hS f b (preimageClosedSubspace b Yc).1 ≫
        strictTransformPullbackToSource B S hS f b =
        strictTransformSpaceι B S hS g b (preimageClosedSubspace b Yc).1 ≫
          strictTransformPullbackToSource B S hS g b ≫ ι₀ ≫ c₁ := by
      rw [hp₀, Category.assoc, hp₁S, h1]
    exact congrArg (fun k => k.hom) h
  have hgsep : IsSeparated B S hS g.hom :=
    isSeparated_comp B S hS X₁₀s.ι _ (isSeparated_of_mono _ inferInstance) hc₁fP.1
  have hF₀sep := isSeparated_strictTransformSpaceToBlowUp g b (preimageClosedSubspace b Yc).1 hgsep
  -- the points of `ST(X₁₀)` lie over `X₁₀`, which misses the closure of `T'c ⊇ T''`
  have hT''E : ∀ (e : points B S hS
      (strictTransformSpace B S hS g b (preimageClosedSubspace b Yc).1).1)
      (u : points B S hS U.1.toFunctor),
      pointsMap B S hS _ U.1.ι u = pointsMap B S hS _ (p₀.hom ≫ (strictTransformSpaceι B S hS f b
        (preimageClosedSubspace b Yc).1 ≫ strictTransformPullbackToSource B S hS f b).hom) e →
      u ∉ T'' := by
    intro e u hu huT
    have hmG : pointsMap B S hS _ X₁₀s.ι (pointsMap B S hS _ (strictTransformSpaceι B S hS g b
        (preimageClosedSubspace b Yc).1 ≫ strictTransformPullbackToSource B S hS g b).hom e) ∈
        G := by
      rw [← hX₁₀pts]
      exact Set.mem_range_self _
    refine hGK' hmG (subset_closure ⟨u, hT'T'c (Or.inr huT), ?_⟩)
    rw [hu, hp₀S, pointsMap_comp_apply, pointsMap_comp_apply]
  -- `p₀` is a monomorphism over `U`
  have hmonoU : ∀ (T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (w w' : T ⟶
      (strictTransformSpace B S hS g b (preimageClosedSubspace b Yc).1).1),
      w ≫ p₀.hom = w' ≫ p₀.hom →
      Subfunctor.range (w ≫ p₀.hom ≫ (strictTransformSpaceι B S hS f b
        (preimageClosedSubspace b Yc).1 ≫ strictTransformPullbackToSource B S hS f b).hom) ≤
        V.1.preimage f.hom → w = w' := by
    intro T w w' hww hw
    have hk : ∀ k : T ⟶ (strictTransformSpace B S hS g b (preimageClosedSubspace b Yc).1).1,
        k ≫ p₀.hom ≫ (strictTransformSpaceι B S hS f b (preimageClosedSubspace b Yc).1 ≫
          strictTransformPullbackToSource B S hS f b).hom =
        (k ≫ (strictTransformSpaceι B S hS g b (preimageClosedSubspace b Yc).1 ≫
          strictTransformPullbackToSource B S hS g b).hom ≫ X₁₀s.ι) ≫ c₁.hom := by
      intro k
      rw [hp₀S]
      simp only [Category.assoc]
    have hx : w ≫ (strictTransformSpaceι B S hS g b (preimageClosedSubspace b Yc).1 ≫
        strictTransformPullbackToSource B S hS g b).hom = w' ≫
          (strictTransformSpaceι B S hS g b (preimageClosedSubspace b Yc).1 ≫
            strictTransformPullbackToSource B S hS g b).hom := by
      refine (cancel_mono X₁₀s.ι).1 ?_
      rw [Category.assoc, Category.assoc]
      refine eq_of_comp_eq_of_range_le_preimage hc₁ U hZ₁U _ _ ?_ ?_
      · rw [← hk, ← hk, ← Category.assoc, hww, Category.assoc]
      · rwa [← hk]
    refine strictTransformSpace_hom_ext g b _ w w' hx ?_
    rw [← hp₀F', ← Category.assoc, hww, Category.assoc]
  refine ⟨_, p₀, (congrArg (IsFlat B S hS) hp₀F').mpr hF₀flat,
    (congrArg (IsLocallyOfFinitePresentation B S hS) hp₀F').mpr hF₀fp.1,
    (congrArg (IsSeparated B S hS) hp₀F').mpr hF₀sep, hT''E, hmonoU, fun abar habar => ?_⟩
  have hF₁P : IsProper B S hS (strictTransformSpaceToBlowUp B S hS (c₁ ≫ f) b
      (preimageClosedSubspace b Yc).1).hom :=
    isProper_strictTransformSpaceToBlowUp_of_isProper (c₁ ≫ f) b _ hc₁fP
  have hFsep : IsSeparated B S hS (strictTransformSpaceToBlowUp B S hS f b
      (preimageClosedSubspace b Yc).1).hom :=
    isSeparated_strictTransformSpaceToBlowUp f b _ hf.1
  have hp₁P : IsProper B S hS p₁.hom := by
    refine isProper_of_comp_of_isSeparated B S hS
      (strictTransformSpace B S hS (c₁ ≫ f) b (preimageClosedSubspace b Yc).1).2
      (strictTransformSpace B S hS f b (preimageClosedSubspace b Yc).1).2 Y'.2 p₁.hom _ ?_ hFsep
    rwa [← hp₁B] at hF₁P
  have hp₁cl : IsClosedMap (pointsMap B S hS _ p₁.hom) :=
    isClosedMap_pointsMap_of_pullback_fst_id B S hS p₁.hom
      (hp₁P.2.2 _ (strictTransformSpace B S hS f b (preimageClosedSubspace b Yc).1).2 (𝟙 _))
  -- the points of `ST(X₁)` over the closed set `Tc ⊇ |A|`
  set S₁ : Set (points B S hS
      (strictTransformSpace B S hS (c₁ ≫ f) b (preimageClosedSubspace b Yc).1).1) :=
    pointsMap B S hS _ (strictTransformSpaceι B S hS (c₁ ≫ f) b (preimageClosedSubspace b Yc).1 ≫
      strictTransformPullbackToSource B S hS (c₁ ≫ f) b).hom ⁻¹'
        (pointsMap B S hS _ c₁.hom ⁻¹' (pointsMap B S hS _ U.1.ι '' Tc)) with hS₁
  set C := openComplementOfClosedSubspace B S hS X Z₁
  have hUC : U.1 ≤ C.1 := le_openComplementOfClosedSubspace Z₁ U hZ₁U
  have := isIso_fromPreimage_openComplement hc₁
  have hAS₁ : pointsMap B S hS _ (strictTransformSpaceι B S hS f b (preimageClosedSubspace b Yc).1 ≫
      strictTransformPullbackToSource B S hS f b).hom ⁻¹'
        Set.range (pointsMap B S hS _ (A.1.ι ≫ (V.1.preimage f.hom).ι)) ⊆
      pointsMap B S hS _ p₁.hom '' S₁ := by
    rintro a ⟨α, hα⟩
    set u := pointsMap B S hS _ A.1.ι α with hu
    have hπa : pointsMap B S hS _ U.1.ι u = pointsMap B S hS _
        (strictTransformSpaceι B S hS f b (preimageClosedSubspace b Yc).1 ≫
          strictTransformPullbackToSource B S hS f b).hom a := by
      rw [hu, ← pointsMap_comp_apply]
      exact hα
    -- a point of `X₁` over the image of `a`, which lies in `U`
    set y := pointsMap B S hS _ (Subfunctor.homOfLe hUC) u with hy
    set x₁ := pointsMap B S hS _ (C.1.preimage c₁.hom).ι
      (pointsMap B S hS _ (inv (C.1.fromPreimage c₁.hom)) y) with hx₁
    have hx₁c : pointsMap B S hS _ c₁.hom x₁ = pointsMap B S hS _ U.1.ι u := by
      rw [hx₁, ← pointsMap_comp_apply, ← Subfunctor.fromPreimage_ι, pointsMap_comp_apply,
        ← pointsMap_comp_apply _ _ _ (inv (C.1.fromPreimage c₁.hom)), IsIso.inv_hom_id,
        pointsMap_id, id, hy, ← pointsMap_comp_apply, Subfunctor.homOfLe_ι]
    have hfV : pointsMap B S hS _ f.hom (pointsMap B S hS _ c₁.hom x₁) ∈
        subspacePointSet B S hS Y.1 V.1 := by
      rw [hx₁c, ← pointsMap_comp_apply, ← Subfunctor.fromPreimage_ι V.1 f.hom,
        pointsMap_comp_apply]
      exact Set.mem_range_self _
    obtain ⟨a₁, ha₁, hπa₁⟩ := exists_strictTransformSpace_point_of_notMem Yc hb f c₁ p₁ hp₁ι a
      x₁ (hx₁c.trans hπa) (fun h => Set.disjoint_left.1 hYcV hfV h)
    refine ⟨a₁, ?_, ha₁⟩
    rw [hS₁, Set.mem_preimage, Set.mem_preimage, hπa₁, hx₁c]
    exact Set.mem_image_of_mem _ (hAUTc ⟨α, rfl⟩)
  obtain ⟨a₁, ha₁cl, ha₁⟩ : abar ∈ pointsMap B S hS _ p₁.hom '' closure S₁ :=
    closure_minimal (hAS₁.trans (Set.image_mono subset_closure)) (hp₁cl _ isClosed_closure) habar
  -- `a₁` lies over `X₁₀`, so it comes from `ST(X₁₀)`
  have hπ₁G : pointsMap B S hS _ (strictTransformSpaceι B S hS (c₁ ≫ f) b
      (preimageClosedSubspace b Yc).1 ≫ strictTransformPullbackToSource B S hS (c₁ ≫ f) b).hom
        a₁ ∈ G :=
    hKG (Continuous.closure_preimage_subset (continuous_pointsMap B S hS _) _ ha₁cl)
  rw [← hX₁₀pts] at hπ₁G
  obtain ⟨x₀, hx₀⟩ := hπ₁G
  obtain ⟨a₀, ha₀, -⟩ := exists_strictTransformSpace_point_of_isEtale Yc hb (c₁ ≫ f) ι₀
    (isEtale_ι_of_isOpenSubspace hX₁₀) p₀₁ hp₀₁ι a₁ x₀ hx₀
  -- the open `V' = b⁻¹(V)` of the blowup
  set V' : OpenSubspaces B S hS Y'.1 :=
    ⟨V.1.preimage b.hom, isOpenSubspace_preimage B S hS b.hom V.1 Y.2 Y'.2 V.2⟩
  have hF₁V' : ∀ s ∈ S₁, pointsMap B S hS _ (strictTransformSpaceToBlowUp B S hS (c₁ ≫ f) b
      (preimageClosedSubspace b Yc).1).hom s ∈ subspacePointSet B S hS Y'.1 V'.1 := by
    rintro s ⟨w, hw, hws⟩
    change _ ∈ Set.range (pointsMap B S hS _ (V.1.preimage b.hom).ι)
    rw [range_pointsMap_preimage_ι, Set.mem_preimage, ← pointsMap_comp_apply]
    have hsqA : strictTransformSpaceToBlowUp B S hS (c₁ ≫ f) b
        (preimageClosedSubspace b Yc).1 ≫ b =
        (strictTransformSpaceι B S hS (c₁ ≫ f) b (preimageClosedSubspace b Yc).1 ≫
          strictTransformPullbackToSource B S hS (c₁ ≫ f) b) ≫ (c₁ ≫ f) := by
      rw [Category.assoc, Category.assoc,
        (AlgebraicSpaces.isPullback_fiberProduct B S hS (c₁ ≫ f) b).w]
    have hsq : (strictTransformSpaceToBlowUp B S hS (c₁ ≫ f) b
        (preimageClosedSubspace b Yc).1).hom ≫ b.hom =
        (strictTransformSpaceι B S hS (c₁ ≫ f) b (preimageClosedSubspace b Yc).1 ≫
          strictTransformPullbackToSource B S hS (c₁ ≫ f) b).hom ≫ c₁.hom ≫ f.hom :=
      congrArg (fun k => k.hom) hsqA
    rw [hsq, pointsMap_comp_apply, pointsMap_comp_apply, ← hws, ← pointsMap_comp_apply,
      ← Subfunctor.fromPreimage_ι V.1 f.hom, pointsMap_comp_apply]
    exact Set.mem_range_self _
  have hF₀a₀ : pointsMap B S hS _ (strictTransformSpaceToBlowUp B S hS g b
      (preimageClosedSubspace b Yc).1).hom a₀ ∈ closure (subspacePointSet B S hS Y'.1 V'.1) := by
    have hS₁V' : S₁ ⊆ pointsMap B S hS _ (strictTransformSpaceToBlowUp B S hS (c₁ ≫ f) b
        (preimageClosedSubspace b Yc).1).hom ⁻¹' subspacePointSet B S hS Y'.1 V'.1 := hF₁V'
    have h := Continuous.closure_preimage_subset (continuous_pointsMap B S hS _) _
      (closure_mono hS₁V' ha₁cl)
    rw [Set.mem_preimage, ← ha₀, ← pointsMap_comp_apply] at h
    rwa [← hp₀₁B]
  -- `F₀ : ST(X₁₀) ⟶ Y'` is quasi-finite over `V'`, hence over its closure
  have hF₀qfV : ∀ x, pointsMap B S hS _ (strictTransformSpaceToBlowUp B S hS g b
      (preimageClosedSubspace b Yc).1).hom x ∈ subspacePointSet B S hS Y'.1 V'.1 →
      IsQuasiFiniteAt B S hS (strictTransformSpaceToBlowUp B S hS g b
        (preimageClosedSubspace b Yc).1).hom x := by
    intro x hx
    refine isQuasiFiniteAt_comp B S hS (strictTransformPullback B S hS g b).2 Y'.2 _ _ x
      (isQuasiFiniteAt_of_isLocallyQuasiFinite B S hS
        (strictTransformSpace B S hS g b (preimageClosedSubspace b Yc).1).2
        (isLocallyQuasiFinite_of_isImmersion B S hS _ (isImmersion_of_isClosedImmersion B S hS
          (strictTransform B S hS g b (preimageClosedSubspace b Yc).1).2.2)) x) ?_
    have sq := AlgebraicSpaces.isPullback_hom B S hS
      (AlgebraicSpaces.isPullback_fiberProduct B S hS g b).flip
    refine (isQuasiFiniteAt_iff_of_isPullback B S hS sq hX₁₀.1 Y.2 Y'.2 hgft.1 _).2 ?_
    have hn : pointsMap B S hS _ (strictTransformPullbackToSource B S hS g b).hom
        (pointsMap B S hS _ (strictTransformSpaceι B S hS g b (preimageClosedSubspace b Yc).1).hom
          x) ∈ Set.range (pointsMap B S hS _ N.ι) := by
      rw [hNdef, range_pointsMap_preimage_ι, Set.mem_preimage, ← pointsMap_comp_apply,
        ← sq.w, pointsMap_comp_apply]
      change pointsMap B S hS _ ((strictTransformSpaceι B S hS g b
        (preimageClosedSubspace b Yc).1).hom ≫ (strictTransformPullbackToBlowUp B S hS g b).hom)
          x ∈ Set.range (pointsMap B S hS _ (V.1.preimage b.hom).ι) at hx
      rwa [range_pointsMap_preimage_ι, Set.mem_preimage, pointsMap_comp_apply] at hx
    obtain ⟨n, hn⟩ := hn
    have hNqf : IsLocallyQuasiFinite B S hS (N.ι ≫ g.hom) := by
      rw [← Subfunctor.fromPreimage_ι V.1 g.hom]
      exact isLocallyQuasiFinite_of_isEtale B S hS Y.2
        (isEtale_comp B S hS hNetale (isEtale_ι_of_isOpenSubspace V.2))
    have h := isQuasiFiniteAt_of_isOpenSubspace B S hS N hN hNqf n
    rwa [hn] at h
  have hF₀qf := isQuasiFiniteAt_of_mem_closure_of_isFlat _ hF₀flat hF₀fp.1 V' hF₀qfV a₀ hF₀a₀
  have hp₀a₀ : pointsMap B S hS _ p₀.hom a₀ = abar := by
    change pointsMap B S hS _ (p₀₁.hom ≫ p₁.hom) a₀ = _
    rw [pointsMap_comp_apply, ha₀, ha₁]
  exact ⟨a₀, hp₀a₀, (congrArg (fun m => IsQuasiFiniteAt B S hS m a₀) hp₀F').mpr hF₀qf⟩

end AlgebraicGeometry.Space
