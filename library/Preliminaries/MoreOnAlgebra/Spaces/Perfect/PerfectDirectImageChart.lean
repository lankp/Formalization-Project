/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PerfectDirectImageChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildePerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.AffineScheme
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineSituation
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ChartSliceTransport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedPerfectPseudoCoherentTransport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotPow
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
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
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Finiteness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartSurjectivityFromCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentChartSectionsFinite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.CommutativeAlgebra.Noetherian.ArtinRees
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelAffineSurjectivityFromCartesian
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoherentCompletionFunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.LeftQuasiInverse
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.UnitIdeal
public import Mathlib
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingCategory.GlueingDatum
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingCategory.Adjunction
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Basic
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Exact
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Modules
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.BaseChange
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.MainTheorem
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientBijective
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherentSelfChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.Noetherian.CoherentHomology
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.Filtration
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFiniteType
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentialsSchemeComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildeTorAmplitude
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.LocalTorAmplitude
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.CohomologyOfSheaves.TransportAlongAnIsomorphism
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperClosedSubset
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Comparison
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.DerivedScalarRestriction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsAndPushforward
public import Preliminaries.ModulesOnSites.GlobalSmulFunctoriality
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.CohomologyOfSheaves.TransportAlongIso
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.RingTransport
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.ModuleTransport
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.Relative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentials
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleInverseImageStructureSheaf
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingForget
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Localization.InverseImageComparison
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleRestriction
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Over
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import Preliminaries.ModulesOnSites.Sheaf.DirectImageRestrictScalars
public import Preliminaries.ModulesOnSites.Sheaf.PullbackFlatInverseImage
public import Preliminaries.ModulesOnSites.Sheaf.PullbackModulesOfIsoStructureMap
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.ModulesOnSites.Sheaf.FlatChangeOfRings
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatCoverTensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.FlatSheafification
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPreservesColimits
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsExactness
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposUnitStructureMap
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackFree
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackPresentationTransport
public import Preliminaries.ModulesOnSites.Sheaf.ToposTerminalSections
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialImage
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjointPullPush
public import Preliminaries.ModulesOnSites.ToposThickening.RestrictScalarsEssentialImage
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.SitesAndSheaves.EmptySheaf
public import Preliminaries.ModulesOnSites.Colimits
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import SchemeTheory.ConstructionsOfSchemes.QcohOverAlgebra.RestrictScalars
public import Preliminaries.ModulesOnSites.ToposThickening.ExtensionDifference
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Preliminaries.SheavesOnSpaces.RingedSpace.Thickening
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.IdealTorsionFree
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.ModulesOnSites.Sheaf.TensorPresentations
public import Preliminaries.SheavesOfModules.TensorExactness
public import Preliminaries.SheavesOfModules.Sheaves.Functors.Module.ExactSupport
public import Preliminaries.SheavesOnSpaces.Functors.Module.EnoughInjectives
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedTopoi
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposId
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.FlatMorphisms.UliftTransport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoherentProperSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageUniformBound
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZeroExact
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.MapBifunctorNatIso
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
public import Preliminaries.MoreOnAlgebra.TotalComplexTransport
public import Preliminaries.DerivedCategories.Resolution.InjectiveResolution
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.DerivedCategories.StupidTruncation
public import Preliminaries.CohomologyOnSites.ChaoticSite.DerivedColimitPointResolution
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorLocalization
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Preliminaries.MoreOnAlgebra.Perfect.FibreCriterion.FibreCohomologyVanishing
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorOfStrictlyPerfectComplexes
public import Preliminaries.ModulesOnSites.Sheaf.TensorRightScalar
public import Preliminaries.Categories.Localization.AbsoluteLeftDerivedAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationSquareStep
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import SchemeTheory.MorphismsOfSchemes.IdealSheafRestrict.Basic
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import Preliminaries.CohomologyOfSheaves.CechTotalComplex.AlternatingCechComputesDerivedSections
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.EventualBijective
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.CanonicalSymSurjective
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.DegreeOne

/-!
# Perfectness of a derived direct image on an affine chart of the base

This file proves the chart-local core of Stacks 08IS.  Let `f : X ⟶ Y` be a morphism of algebraic
spaces whose higher direct images of quasi-coherent modules vanish uniformly from degree `N` on,
along every base change (Stacks 073G), let `E ∈ D(𝒪_X)` be bounded below with quasi-coherent
cohomology and represented, in `D(f⁻¹𝒪_Y)`, by a complex of flat modules concentrated in `[a, b]`,
and suppose that `Rf_*E` has coherent cohomology vanishing in large degrees.  Then the restriction
of `Rf_*E` to every Noetherian affine étale chart `V` of `Y` is perfect.

## References

* [Stacks Project, Tag 08IS](https://stacks.math.columbia.edu/tag/08IS)
* [Stacks Project, Tag 068V](https://stacks.math.columbia.edu/tag/068V)
* [Stacks Project, Tag 073G](https://stacks.math.columbia.edu/tag/073G)
* [Stacks Project, Tag 08GE](https://stacks.math.columbia.edu/tag/08GE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

attribute [local instance 5000] SheafOfModules.instAbelian

namespace DCAG.SheafOfModules.Tensor

universe w' v' u'

section Unitor

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w'})
  [HasSheafify J AddCommGrpCat.{w'}] [J.WEqualsLocallyBijective AddCommGrpCat.{w'}]

open MonoidalCategory

/-- The monoidal structure on presheaves of modules over the underlying ring presheaf, which the
sheaf tensor product sheafifies. -/
local instance monoidalPresheavesOfModulesUnitor :
    MonoidalCategory (PresheafOfModules.{w'} (ringSheaf R).obj) :=
  inferInstanceAs (MonoidalCategory
    (PresheafOfModules.{w'} (R.obj ⋙ forget₂ CommRingCat RingCat)))

/-- The naturality of the left unit constraint, stated on the sheafified presheaf tensor product:
it combines the naturality of the presheaf left unitor with that of the counit of
`sheafificationForgetAdjunction`. -/
private lemma sheafification_leftUnitor_counit_naturality
    {M M' : _root_.SheafOfModules.{w'} (ringSheaf R)} (f : M ⟶ M') :
    (sheafification R).map (𝟙_ (PresheafOfModules (ringSheaf R).obj) ◁ f.val) ≫
        (sheafification R).map (λ_ M'.val).hom ≫ (sheafificationForgetAdjunction R).counit.app M' =
      ((sheafification R).map (λ_ M.val).hom ≫ (sheafificationForgetAdjunction R).counit.app M) ≫
        f :=
  calc _ = (sheafification R).map ((λ_ M.val).hom ≫ f.val) ≫
        (sheafificationForgetAdjunction R).counit.app M' := by
          rw [← MonoidalCategory.leftUnitor_naturality]; exact (Functor.map_comp_assoc _ _ _ _).symm
    _ = (sheafification R).map (λ_ M.val).hom ≫ (sheafification R).map f.val ≫
        (sheafificationForgetAdjunction R).counit.app M' := Functor.map_comp_assoc _ _ _ _
    _ = _ := (congrArg _ ((sheafificationForgetAdjunction R).counit.naturality f)).trans
        (Category.assoc _ _ _).symm

/-- The left unit constraint `𝒪 ⊗ M ≅ M` of the sheaf tensor product is natural in `M`. -/
theorem sheafTensorUnitIsoLeft_naturality {M M' : _root_.SheafOfModules.{w'} (ringSheaf R)}
    (f : M ⟶ M') :
    ((sheafTensor R).obj (_root_.SheafOfModules.unit (ringSheaf R))).map f ≫
        (sheafTensorUnitIsoLeft R M').hom =
      (sheafTensorUnitIsoLeft R M).hom ≫ f :=
  sheafification_leftUnitor_counit_naturality R f

end Unitor

section Gap

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w'})
  [HasSheafify J AddCommGrpCat.{w'}] [J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasDerivedCategory (_root_.SheafOfModules.{w'} (ringSheaf R))]
  [∀ (K L : CochainComplex (_root_.SheafOfModules.{w'} (ringSheaf R)) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor R).flip (ComplexShape.up ℤ)]
  {A : Type*} [CommRing A] [Linear A (_root_.SheafOfModules.{w'} (ringSheaf R))]
  (ψ : A →+* DCAG.Cohomology.SiteModules.GlobalSectionRing (ringSheaf R))
  (hψ : ∀ (a : A) (M : _root_.SheafOfModules.{w'} (ringSheaf R)),
    a • 𝟙 M = DCAG.Cohomology.SiteModules.globalSmul _ (ψ a) M)

/-- The rings of sections of a sheaf of commutative rings, read as a sheaf of rings, are
commutative. -/
instance (U : Cᵒᵖ) : IsMulCommutative ((commRingSheafToRingSheaf R).obj.obj U) :=
  ⟨⟨fun a b => mul_comm (G := R.obj.obj U) a b⟩⟩

end Gap

end DCAG.SheafOfModules.Tensor

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] SmallEtale.preservesFiniteLimits_associatedModule

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] Abelian.hasFiniteBiproducts

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (T : BigFppfOver B S hS)
  [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]

/-- The modules on the small étale site of an algebraic space have finite biproducts, at the
universe of the schemes. -/
instance (priority := high) hasFiniteBiproducts_modules_of_isAlgebraicSpace
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) :
    HasFiniteBiproducts (Modules.{u, u} B S hS F hF) :=
  @Abelian.hasFiniteBiproducts _ _
    (SheafOfModules.instAbelian ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)))

/-- The modules over the inverse image `f⁻¹𝒪_Y` form a Grothendieck abelian category. -/
theorem isGrothendieckAbelian_inverseImageModules {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    IsGrothendieckAbelian.{u}
      (RingedSite.Modules.{u + 1, u, u} (inverseImageRingedSite B S hS f)) :=
  have : EssentiallySmall.{u} (inverseImageRingedSite B S hS f).C := by
    change EssentiallySmall.{u} (SmallEtale B S hS X.1)
    infer_instance
  SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _

/-- The modules over the inverse image `f⁻¹𝒪_Y` have all small coproducts indexed in `Type`. -/
theorem hasColimitsOfSize_inverseImageModules {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    HasColimitsOfSize.{0, 0}
      (RingedSite.Modules.{u + 1, u, u} (inverseImageRingedSite B S hS f)) :=
  have := isGrothendieckAbelian_inverseImageModules B S hS f
  hasColimitsOfSizeShrink.{0, 0, u, u} _

/-- The total complexes of the tensor product exist for modules over the inverse image of the
structure sheaf of the target. -/
instance hasMapBifunctor_sheafTensor_inverseImage {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y)
    (K L : CochainComplex (RingedSite.Modules.{u + 1, u, u} (inverseImageRingedSite B S hS f)) ℤ) :
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor (inverseImageRingedSite B S hS f).O)
      (ComplexShape.up ℤ) :=
  fun _ => @HasColimitsOfShape.has_colimit _ _ _ _
    (@HasColimitsOfSize.has_colimits_of_shape _ _
      (hasColimitsOfSize_inverseImageModules B S hS f) _ _) _

/-- The total complexes of the tensor product exist for modules over the inverse image of the
structure sheaf of the target. -/
instance hasMapBifunctor_sheafTensor_flip_inverseImage {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y)
    (K L : CochainComplex (RingedSite.Modules.{u + 1, u, u} (inverseImageRingedSite B S hS f)) ℤ) :
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor (inverseImageRingedSite B S hS f).O).flip
      (ComplexShape.up ℤ) :=
  fun _ => @HasColimitsOfShape.has_colimit _ _ _ _
    (@HasColimitsOfSize.has_colimits_of_shape _ _
      (hasColimitsOfSize_inverseImageModules B S hS f) _ _) _

end AlgebraicGeometry.Space

end
