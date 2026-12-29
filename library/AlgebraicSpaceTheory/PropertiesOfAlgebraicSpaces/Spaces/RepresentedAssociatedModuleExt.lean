/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAssociatedModuleExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Abelian.Exact
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.RepresentedHigherDirectImageComparison
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExactness
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionComparison
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeMap
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.SitesAndSheaves.WeaklyContractible
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartCohomologyVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartsHaveEnoughObjects
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZeroExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparison
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.Exactness
public import Preliminaries.DerivedCategories.AdmissibleSubcategories
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.SupportedSectionsCanonicalMaps
public import Preliminaries.SetTheory.Coverings
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SetTheory.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import Preliminaries.Topology.Dimension.KrullSupplement
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparisonSupplement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkGerm
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.HomologyComparisonCriteria
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.SectionwiseHomology
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardInduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModuleEssSurjFromChart
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCoherator
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackEquivalenceOfIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import SchemeTheory.MoreOnGroupoidSchemes.OverPullback
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import SchemeTheory.GroupoidSchemes.Stabilizer.Restriction
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.Varieties.Geometrically.BaseChange
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.ZariskiSite
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Preliminaries.DerivedCategories.HomotopyCategory.Adjunction
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.CategoryTheory.Localization.HomEquiv
public import SchemeTheory.EtaleCohomology.SmallEtaleAbelianDerivedFunctors
public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.Categories.Adjunction.UniqueComp
public import SchemeTheory.EtaleCohomology.IntegralPushforwardBoundedSite
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.RingTheory.Smooth.NoetherianDescent
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.PurelyInseparableDecomposition
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Mathlib.CategoryTheory.Action.Continuous
public import SchemeTheory.EtaleCohomology.GeometricPointFiber
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import Preliminaries.SetTheory.OpenCover
public import SchemeTheory.EtaleCohomology.StalkIsomorphismCriterion
public import SchemeTheory.TopologiesOnSchemes.Etale.BaseChangeCommutation
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRepresentable
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallToBigTopos
public import Preliminaries.Categories.Adjunction.MatesChangeOfCategories
public import SchemeTheory.EtaleCohomology.IntegralPushforwardExact
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso
public import Preliminaries.DerivedCategories.LocalizationLeftKanExtension
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import SchemeTheory.Descent.LocalProperties.Reduced
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import SchemeTheory.EtaleCohomology.GlobalSectionsClosed.InverseImage
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Topology.Maps.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections
public import SchemeTheory.EtaleCohomology.ExtensionByZero.Basic
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.FieldTheory.IsSepClosed
public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.FibreComparison
public import SchemeTheory.MoreOnMorphisms.GenericFibre.ShrinkingConsequences
public import SchemeTheory.MoreOnMorphisms.ResidueField
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.Varieties.Geometrically.ConnectedSeparableClosure
public import SchemeTheory.Varieties.Geometrically.QuasiCompactOpen
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import SchemeTheory.Varieties.Geometrically.ConnectedSeparablyClosed
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import SchemeTheory.EtaleCohomology.EnoughGeometricPoints
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Topology.Constructible
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Tensor
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleAbelian
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.DescentFullyFaithful
public import SchemeTheory.EtaleCohomology.Etale.SupportSections
public import SchemeTheory.EtaleCohomology.ClosedImmersionsPushforward.LiftingMorphisms
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Topology.LocallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.CategoryTheory.Filtered.FinallySmall
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import SchemeTheory.MoreOnFlatness.Etale.LiftAcrossClosedImmersion
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.FiniteType
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedSite
public import Mathlib.CategoryTheory.Sites.Coverage
public import SchemeTheory.Descent.OpenSubsetFpqc
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Subterminal
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.Comparison
public import SchemeTheory.TopologiesOnSchemes.BigSites.LeftKanExtensionExactness
public import Mathlib.CategoryTheory.Functor.Flat
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Preliminaries.Stacks.Sites.Descent.OfRefinement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.RepresentableFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperPermanence
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SectionsOfPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSum
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartSurjectivityFromDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartBaseChangeComparisonBijective
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Exact.Basic
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspaceIdeals
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FittingIdealPullback
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformLocalGenerators
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartDiagramCover
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformShortExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.PhCoveringProperSurjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import Preliminaries.SitesAndSheaves.Pretopology.CombinatorialEquivalence
public import Mathlib.CategoryTheory.Sites.Limits
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FormallySmooth.EtaleCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SmallEtaleBaseChangeMate
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleLocalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleBaseChangeUnitors
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleBaseChange
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Preliminaries.Categories.Adjunction.ConjugateNaturality
public import Preliminaries.Categories.Adjunction.RestrictMates
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Sites.Continuous
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureSheaf
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableEquivalence
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackId
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Affine
public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Shift.Basic
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Preliminaries.ModulesOnSites.Tensor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.RingTheory.Extension.Cotangent.Basic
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
public import Mathlib.Algebra.Lie.OfAssociative
public import Preliminaries.CommutativeAlgebra.SheavesOfRings.CotangentComplex
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Abel
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.ModulesOnSites.Sheaf.RelationsKernel
public import Mathlib.Algebra.Homology.Homotopy
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.QuotientRingSheafRecognition
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Preliminaries.ModulesOnSites.Sheaf.DifferentialsRepresentable
public import Preliminaries.ModulesOnSites.IdealSubsheafLocal
public import Preliminaries.ModulesOnSites.QuotientRingSheaf
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-!
# `Ext` groups of quasi-coherent modules on a represented algebraic space

Let `U` be an object of the big fppf site over `S`, with underlying scheme `T`, and let
`h_U = yoneda.obj U` be the algebraic space it represents. The associated-module functor
`(-)^a : Mod(𝒪_T) ⥤ Mod(𝒪_{h_U})` of Stacks 03DU (4) is exact and left adjoint to the direct image
`ε_*` to the Zariski site. For `𝓖` quasi-coherent the unit `𝓖 ⟶ ε_*(𝓖^a)` is an isomorphism
(Stacks 0GN7) and `𝓖^a` is `ε_*`-acyclic (Stacks 03DW), so `(-)^a` is bijective on
`Ext^n(𝓕, 𝓖)` for every `𝓕`. The same holds for the restriction of modules to the `Type u` model
of the small étale site of an algebraic space, an equivalence of categories.

## Main results

* `AlgebraicGeometry.Space.isIso_representedAssociatedModuleZariskiAdjunction_unit_app`: the unit
  of `(-)^a ⊣ ε_*` is an isomorphism at a quasi-coherent module.

## References

* [Stacks Project, Tag 0GN7](https://stacks.math.columbia.edu/tag/0GN7)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 015D](https://stacks.math.columbia.edu/tag/015D)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

attribute [local instance 5000] SheafOfModules.instAbelian

universe w w' u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- **The unit of `(-)^a ⊣ ε_*` is an isomorphism at a quasi-coherent module** (Stacks 0GN7): it
is the unit of the associated-module adjunction of the small étale site of the scheme, followed
by the image of the unit of an equivalence. -/
theorem isIso_representedAssociatedModuleZariskiAdjunction_unit_app
    (F : ((BigFppfOver.toScheme B S hS).obj U).Modules) (hF : F.IsQuasicoherent) :
    IsIso ((representedAssociatedModuleZariskiAdjunction B S hS U).unit.app F) := by
  have := _root_.AlgebraicGeometry.SmallEtale.unitIsoOnQuasicoherent (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⟨F, hF⟩
  rw [show representedAssociatedModuleZariskiAdjunction B S hS U =
      (_root_.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).comp
        (representedModuleEquivalence.{u, u} B S hS U).toAdjunction from rfl,
    Adjunction.comp_unit_app]
  have : IsIso ((representedModuleEquivalence.{u, u} B S hS U).toAdjunction.unit.app
      ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj F)) := by
    rw [Equivalence.toAdjunction_unit]
    infer_instance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (Functor.map_isIso _ _)

end AlgebraicGeometry.Space

end
