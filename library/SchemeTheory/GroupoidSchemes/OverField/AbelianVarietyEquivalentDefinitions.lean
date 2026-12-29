/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/AbelianVarietyEquivalentDefinitions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Group.Smooth
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.OverField.AbelianVariety
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleTransport.Basic
public import SchemeTheory.LimitsOfSchemes.EventualFiniteness.Basic
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.Topology.Sets.OpenCover
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.LimitsOfSchemes.CanonicalAffine
public import SchemeTheory.LimitsOfSchemes.PullbackCanonical
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.StructureSheafCoherent
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.Topology.Sheaves.Abelian
public import SchemeTheory.LimitsOfSchemes.Invertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationCokernel
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.FiniteTypeEssentiallySmall
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationExtension
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationBiproduct
public import SchemeTheory.LimitsOfSchemes.AffineFaithful
public import SchemeTheory.LimitsOfSchemes.Descend
public import Mathlib.CategoryTheory.Presentable.Directed
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import Preliminaries.SheavesOfModules.ResolutionsAndBounds.BiproductQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import SchemeTheory.Descent.Modules.FpqcFinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
public import SchemeTheory.LimitsOfSchemes.LocalDescentRefine
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import SchemeTheory.LimitsOfSchemes.InvertibleUnconditional
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Affine
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.NormInvertible.Basic
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.Morphisms.FiniteLocallyFree.Norm
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import Preliminaries.SheavesOfModules.PicardGroup.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import Preliminaries.CohomologyOfSheaves.NormInvertible.Generators
public import Mathlib.AlgebraicGeometry.ResidueField
public import SchemeTheory.Divisors.Norm.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.FiniteSet
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import SchemeTheory.Descent.EtaleLocal.Fiber
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.Divisors.CanonicalSectionNonvanishing
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.CohomologyOfSchemes.Coherent.AffineDiagonal
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Vanishing
public import Preliminaries.CohomologyOfSheaves.LeraySectionsCollapse.Basic
public import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineMorphismCohomology.Collapse
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses
public import Preliminaries.Categories.Abelian.DeltaFunctor.Precomp
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.ModuleCohomologyDeltaFunctor
public import SchemeTheory.Divisors.EffectiveCartier.CodimensionOne
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Zero
public import SchemeTheory.GroupoidSchemes.OverField.QuasiCompact
public import SchemeTheory.GroupoidSchemes.OverField.Separated
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.FiniteOverDenseOpen
public import SchemeTheory.MorphismsOfSchemes.Smooth.EtaleAffineSpace
public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAvoidance.FromAmple
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Covering
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
public import SchemeTheory.PropertiesOfSchemes.Normal
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect
public import Preliminaries.SheavesOfModules.InvertibleBridge.Basic
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.PropertiesOfSchemes.NonvanishingAffineIntersection.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Ample
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.Varieties.StarCover
public import Preliminaries.CohomologyOfSheaves.Perfect.ProperFlatFamily.UniversalDirectImage
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
public import SchemeTheory.Divisors.Meromorphic.Denominators
public import SchemeTheory.Divisors.MeromorphicSectionsConstant
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import Preliminaries.SheavesOnSpaces.PullbackTensor.StalkFormula
public import Preliminaries.SheavesOfModules.Invertible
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
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Globalization
public import SchemeTheory.Divisors.NonZeroDivisorNowhereDense
public import SchemeTheory.Divisors.TotalQuotientSheafSections
public import SchemeTheory.MorphismsOfSchemes.RationalFunctions.Basic
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import Mathlib.Topology.Sheaves.Functors
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Embedded
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.DenominatorSupport
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.Divisors.Meromorphic.DenominatorRule
public import SchemeTheory.Divisors.Meromorphic.DenominatorsInclusion
public import SchemeTheory.Divisors.TensorComparison
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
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
public import Preliminaries.CommutativeAlgebra.Ideal.SymbolicPower
public import Mathlib.RingTheory.Localization.AsSubring
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import SchemeTheory.Divisors.InvertiblePullbackFlat.Stalks
public import SchemeTheory.Divisors.InvertiblePullbackFlat.FiberChart
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorPowerGenerator
public import SchemeTheory.Divisors.ConstantGenericStalk
public import SchemeTheory.Divisors.Meromorphic.ConstantOnIntegral
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.MoreOnAlgebra.PicardUFD.Affine
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.StructureSheaf
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import SchemeTheory.Varieties.Defs.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.PropertiesOfSchemes.NoetherianClosedPoints
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.Varieties.Smooth.Regular
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import SchemeTheory.Varieties.ClosedCoverGlue.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Irreducible
public import SchemeTheory.GroupoidSchemes.OverField.Irreducible
public import SchemeTheory.GroupoidSchemes.Subgroups.Defs
public import SchemeTheory.MorphismsOfSchemes.Flat.ClosedSubscheme
public import SchemeTheory.Varieties.Geometrically.ConnectedCriterion
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import SchemeTheory.MorphismsOfSchemes.HProjective.AmpleBase
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorLargePowersReduction
public import SchemeTheory.MorphismsOfSchemes.HProjective.QuasiProjective
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.MorphismsOfSchemes.Projective.Basic
public import SchemeTheory.MorphismsOfSchemes.Proper.LocallyProjective
public import SchemeTheory.MorphismsOfSchemes.ProjectiveBundleProperFiniteType.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import Preliminaries.Categories.FiberedInGroupoids
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Preliminaries.SheavesOfModules.PullbackInvertible.RingedSpace
public import SchemeTheory.MorphismsOfSchemes.AmplePullback.TensorLargePowers
public import SchemeTheory.MorphismsOfSchemes.HProjective.AffineBase
public import SchemeTheory.MorphismsOfSchemes.ProperRelativeAmpleProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.HProjective
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionTwistGapUniform
public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjFromSections
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartCocycle
public import SchemeTheory.MorphismsOfSchemes.ProductFamilyRatio.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjGlobalSectionsAppTop.Consumers
public import SchemeTheory.PropertiesOfSchemes.ColimitClose.Basic
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerPullbackMultiplication
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartPullbackCotensorator
public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjRatios
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.MulSecInjective
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.Varieties.ProjectiveSpace.HyperplaneTwistSequence
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerIntegerCoherence
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import SchemeTheory.PropertiesOfSchemes.FinGenFromCover.Powers
public import SchemeTheory.MorphismsOfSchemes.BasisRoute.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleImplications.Basic
public import SchemeTheory.PropertiesOfSchemes.TensorSheafSpellingIso.Strict
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartRatioPullback
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleVeroneseRestrict
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistGradedPieces
public import Preliminaries.SheavesOfModules.GradedSectionRing.UnitShiftSectionTensor
public import SchemeTheory.ConstructionsOfSchemes.Constructions.CoherentMulSections
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.MoreOnMorphisms.Constructions.ProjConeChart
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.ChartSections
public import SchemeTheory.LimitsOfSchemes.AffineHom
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartQcoh
public import SchemeTheory.ConstructionsOfSchemes.Category.ModuleCat.Sheaf.DegreeZeroLocalizationArbitraryDegree
public import SchemeTheory.MoreOnMorphisms.Constructions.ProjConeTwistPresentation
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import SchemeTheory.Divisors.RelativeProj
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Nested
public import SchemeTheory.ConstructionsOfSchemes.ProjPolynomialSections.GradedIso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualSurjective
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveCohomology.TwistSections
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStructureRestriction
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Module.GradedModule
public import Preliminaries.CommutativeAlgebra.DirectSum.RangeGrading
public import Mathlib.Algebra.DirectSum.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistSectionRing
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjSheafFunctoriality.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistTheta.DegreeSection
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import SchemeTheory.ConstructionsOfSchemes.TwistMultTransport.Structural
public import Preliminaries.SheavesOfModules.TensorExactness
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjModuleRestriction
public import Preliminaries.ModulesOnSites.Sheaf.PullbackContinuousUnivLE
public import Preliminaries.SitesAndSheaves.LocallyBijectiveUniverse
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStructureSheaf
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjBasicOpen
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjLocalizedRingMap
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.VeroneseGrading
public import Preliminaries.SheavesOnSpaces.Basis.ModuleFMap
public import Preliminaries.SheavesOnSpaces.Basis.ModuleRestriction
public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveCohomology.WeightSplittingNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.GlobalSections
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.ProjShared.RelevantCover
public import Preliminaries.SheavesOnSpaces.SymmetricPullback.Transpose
public import SchemeTheory.Divisors.ConormalAlgebra.GradedPullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Basic
public import Preliminaries.SheavesOnSpaces.Glueing.OModuleMapGluing
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartCocycleMatch
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleClassifyingMorphism
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafBraidingSections
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import SchemeTheory.Divisors.NonvanishingLocusRestrict
public import SchemeTheory.Divisors.SectionPowerOpen
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleFunctorLaws
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.Constructions.RelativeProjMorphismFromSections
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.SectionComponent
public import SchemeTheory.PropertiesOfSchemes.QcqsLocalization
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.LocalOnBase
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.Algebra
public import SchemeTheory.Schemes.AffinePreimageGluing
public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleStructureMorphism
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.CanonicalSymHom
public import SchemeTheory.MorphismsOfSchemes.ChartImmersionFinish.Basic
public import SchemeTheory.MorphismsOfSchemes.StalkwiseGeneration.Ample
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjGradedIdeal.NonnegTruncation
public import SchemeTheory.PropertiesOfSchemes.AmpleGlobalGeneration.Twist
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.MorphismsOfSchemes.Projective.QuasiProjective
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.Data.Fintype.Shrink
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
public import SchemeTheory.MorphismsOfSchemes.FiniteCoproduct
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import SchemeTheory.GroupoidSchemes.Differentials
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.ClosedPointRegularity
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.LocalDimensionCriterion
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.Separable.Defs
public import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.Varieties.Geometrically.ReducedProduct
public import SchemeTheory.MorphismsOfSchemes.FiniteType.NoetherianSource
public import SchemeTheory.MoreOnMorphisms.Morphisms.Projective.ProjectiveOverAmpleBase
public import SchemeTheory.GroupoidSchemes.OverField.IdentityComponentGeometric
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Basic

/-!
# Equivalent definitions of an abelian variety

Let `k` be a field and let `A` be a group scheme over `k`. Remark 0H2U lists three sets of
properties,

* projective, proper,
* geometrically irreducible, irreducible, geometrically connected, connected,
* smooth, geometrically reduced,

and asserts that choosing one property from each set — sixteen choices in all — always
characterizes an abelian variety in the sense of Definition 03RO, namely a group scheme which is
a proper, geometrically integral variety.

The remark's own argument is not sixteen separate proofs. Within each set the properties are
ordered by strength, so the sixteen conjunctions are sandwiched between the strongest choice,
"projective, geometrically irreducible, smooth", and the weakest, "proper, connected,
geometrically reduced". The remark therefore proves two things: that the weakest choice already
forces `A` to be an abelian variety, and that an abelian variety satisfies the strongest choice.
That is the route formalized here.

## Main results

* `geometricallyIrreducible_of_isProper_of_connectedSpace_of_geometricallyReduced` (in the
  namespace `AlgebraicGeometry`) is the step the remark isolates: a proper, connected,
  geometrically reduced group scheme over a field is geometrically irreducible.
* `AlgebraicGeometry.isAbelianVariety_of_isProper_of_connectedSpace_of_geometricallyReduced`
  is the weakest choice: such a group scheme is an abelian variety.
* `AlgebraicGeometry.smooth_of_isAbelianVariety` and
  `AlgebraicGeometry.isProjective_of_isAbelianVariety` (Tag 0BFA) are the converse direction, two
  of the three components of the strongest choice; the third, geometric irreducibility, is found
  by instance search, `AlgebraicGeometry.IsAbelianVariety` extending geometric integrality.
  `AlgebraicGeometry.geometricallyConnected_of_isAbelianVariety` is the one weaker option that no
  existing instance draws from them.

## Implementation notes

"Projective" is `AlgebraicGeometry.IsProjective`, the first condition of Tag 01W8, which is the
source's notion. It implies properness by `AlgebraicGeometry.IsProjective.isProper`, the
remark's citation of Tag 01WC, and an abelian variety is projective by Tag 0BFA, which is the
projectivity half of Proposition 03RP that the remark cites for the strongest choice.

"Connected" and "irreducible" are said of the underlying topological space of `A`, and the
geometric versions are Mathlib's `AlgebraicGeometry.GeometricallyConnected` and
`AlgebraicGeometry.GeometricallyIrreducible` of the structure morphism; the remaining options are
`AlgebraicGeometry.IsProper`, `AlgebraicGeometry.Smooth` and
`AlgebraicGeometry.GeometricallyReduced` of the structure morphism.

Geometric irreducibility of a connected group scheme is obtained from Tag 047M, which produces it
for the closed subscheme cut out by the vanishing ideal of an irreducible component containing the
identity. Here the whole space is that component, and its vanishing ideal is the nilradical; the
two private lemmas transport the resulting geometric irreducibility of the reduction along the
universal homeomorphism `A_red ⟶ A`, which is where geometric reducedness of `A` is not needed —
it is needed instead for `AlgebraicGeometry.smooth_of_grpObj`.

## References

* [Stacks Project, Tag 0H2U](https://stacks.math.columbia.edu/tag/0H2U)
* [Stacks Project, Tag 0BFC](https://stacks.math.columbia.edu/tag/0BFC)
* [Stacks Project, Tag 03RO](https://stacks.math.columbia.edu/tag/03RO)
* [Stacks Project, Tag 03RP](https://stacks.math.columbia.edu/tag/03RP)
* [Stacks Project, Tag 0BFA](https://stacks.math.columbia.edu/tag/0BFA)
* [Stacks Project, Tag 0B7Q](https://stacks.math.columbia.edu/tag/0B7Q)
* [Stacks Project, Tag 047M](https://stacks.math.columbia.edu/tag/047M)
* [Stacks Project, Tag 038K](https://stacks.math.columbia.edu/tag/038K)
* [Stacks Project, Tag 01WC](https://stacks.math.columbia.edu/tag/01WC)
* [Stacks Project, Tag 056T](https://stacks.math.columbia.edu/tag/056T)
-/

public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry

open CartesianMonoidalCategory

/-- The reduction of an irreducible group scheme over a field is geometrically irreducible.

This is Tag 047M read at the irreducible component which is the whole space: its vanishing ideal
is the nilradical, so the closed subscheme Tag 047M speaks about is the reduction. -/
@[sga "3 VIA 2.4" "(i), special case", sga "3 VIA 2.6.5" "more general"]
private theorem geometricallyIrreducible_nilradical_of_irreducibleSpace
    (k : Type u) [Field k] (G : Over (Spec (.of k))) [GrpObj G]
    [IrreducibleSpace G.left] :
    GeometricallyIrreducible (G.left.nilradical.subschemeι ≫ G.hom) := by
  have hG : G = Over.mk G.hom := by
    cases G
    rfl
  let _ : GrpObj (Over.mk G.hom) := hG ▸ (inferInstance : GrpObj G)
  let Z : irreducibleComponents G.left := ⟨Set.univ, by
    rw [irreducibleComponents_eq_singleton]
    simp⟩
  have h := geometricallyIrreducible_irreducibleComponent_of_identity k G.left G.hom Z
    fun x _ => Set.mem_univ x
  have hZtop :
      (⟨Z.1, isClosed_of_mem_irreducibleComponents Z.1 Z.2⟩ :
        TopologicalSpace.Closeds G.left) = ⊤ := by
    ext x
    simp [Z]
  rwa [hZtop, Scheme.IdealSheafData.vanishingIdeal_top] at h

/-- Geometric irreducibility of the reduction of `X` over `S` transports to `X`: the base change
of `X ×_S Spec K` along `X_red ⟶ X` is a homeomorphism, because `X_red ⟶ X` is a universal
homeomorphism. -/
private alias irreducibleSpace_pullback_of_geometricallyIrreducible_nilradical :=
  AlgebraicGeometry.irreducibleSpace_pullback_of_geometricallyIrreducible_reduction

/-- A proper, connected, geometrically reduced group scheme over a field is geometrically
irreducible.

This is the step the remark isolates, by Tags 0B7Q and 047M: the group scheme is irreducible
because it is connected, hence its reduction is geometrically irreducible, and that transports
back along the universal homeomorphism `A_red ⟶ A`. -/
@[ega "IV 15.6.10" "special case",
  sga "3 IX 5.5" "special case",
  sga "3 VIA 2.4" "(i), special case",
  sga "3 VIA 2.6.5" "(ii), special case"]
theorem geometricallyIrreducible_of_isProper_of_connectedSpace_of_geometricallyReduced
    (k : Type u) [Field k] (A : Over (Spec (.of k))) [GrpObj A]
    [IsProper A.hom] [ConnectedSpace A.left] [GeometricallyReduced A.hom] :
    GeometricallyIrreducible A.hom := by
  have : IrreducibleSpace A.left := irreducibleSpace_of_connectedSpace A
  have hred := geometricallyIrreducible_nilradical_of_irreducibleSpace k A
  refine ⟨fun K _ g Z _ _ hpull => ?_⟩
  let e : Z ≅ pullback A.hom g := (Over.forget A.left).mapIso hpull.isoOverPullback
  exact e.hom.homeomorph.irreducibleSpace_iff.mpr
    (irreducibleSpace_pullback_of_geometricallyIrreducible_nilradical A.hom hred K g)

/-- The weakest of the sixteen choices of Tag 0H2U: a proper, connected, geometrically reduced
group scheme over a field is an abelian variety.

Geometric irreducibility is the previous result, and together with geometric reducedness it gives
geometric integrality by Tag 038K; properness and geometric integrality are Definition 03RO. -/
@[sga "3 IX 5.5" "special case"]
theorem isAbelianVariety_of_isProper_of_connectedSpace_of_geometricallyReduced
    (k : Type u) [Field k] (A : Over (Spec (.of k))) [GrpObj A]
    [IsProper A.hom] [ConnectedSpace A.left] [GeometricallyReduced A.hom] :
    IsAbelianVariety k A := by
  have : GeometricallyIrreducible A.hom :=
    geometricallyIrreducible_of_isProper_of_connectedSpace_of_geometricallyReduced k A
  have : GeometricallyIntegral A.hom :=
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible A.hom
  have hIntegral : IsIntegral A.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (f := A.hom)
  have hvariety : IsProperVariety k A.hom := by
    refine (isProperVariety_iff k A.hom).2 ⟨?_, ‹IsProper A.hom›⟩
    exact { toIsIntegral := hIntegral
            toIsSeparated := inferInstance
            toLocallyOfFiniteType := inferInstance
            toQuasiCompact := inferInstance }
  exact { toIsProperVariety := hvariety
          toGeometricallyIntegral := ‹GeometricallyIntegral A.hom› }

/-- An abelian variety over a field is smooth over that field.

This is the third component of the strongest of the sixteen choices, and Tag 0BFC: an abelian
variety is a group scheme, locally of finite type, and geometrically reduced because it is
geometrically integral. -/
@[ega "IV 15.6.10" "(iii), special case",
  sga "3 VIB 7.8" "special case",
  sga "3 XV 4.6" "special case",
  sga "7 VIII 4.1" "special case"]
theorem smooth_of_isAbelianVariety
    (k : Type u) [Field k] (A : Over (Spec (.of k))) [GrpObj A]
    [IsAbelianVariety k A] : Smooth A.hom :=
  have : GrpObj (Over.mk A.hom) := inferInstanceAs (GrpObj A)
  smooth_of_grpObj A.hom

-- Tag 0BFC is the smoothness of an abelian variety over a field, which is
-- `AlgebraicGeometry.smooth_of_isAbelianVariety` above.
add_to_stacks 0BFC AlgebraicGeometry.smooth_of_isAbelianVariety

end AlgebraicGeometry

end
