/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Flat/PurityFlatInjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import Mathlib.AlgebraicGeometry.Pullbacks
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.PullbackOpen
public import SchemeTheory.Divisors.MorphismWeaklyAssociated.FlatPullback
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.FibrePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionBaseChange
public import SchemeTheory.Divisors.AssociatedPoints.RelativeWeakAssassin
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Divisors.MorphismWeaklyAssociated.SpaceEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
public import Preliminaries.SetTheory.Affine
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPointEtaleLift
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Quot.CurvesPlusStrictlyFull
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportChartZariski
public import Mathlib.Data.List.TFAE
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.FilteredColimits
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselizationColimit
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkBaseChange
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.RingHom.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorIsomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartZariskiStalkOrdinary
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.FlatBaseChange
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.ContainmentConstructible
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import Preliminaries.SetTheory.Cutoff
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CohenMacaulay.Source
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkExactness
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InjectiveQuasicoherentPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Quotients.OrbitSpaces.InvarianceOnOrbits
public import Preliminaries.ModulesOnSites.Spaces.SmallEtaleFlatTopos
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportGeometricStalkCriterion
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AlgebraSheafImageQuasicoherent
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartBaseChangeVanishingChartRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSpacePresentedSections
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankFpqcDescent
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
public import Preliminaries.MoreOnAlgebra.FiniteLocallyFreeRank.Module
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleEnlargementOfOpen.PointsAndDensity
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.AffineEtaleEnlargementOfOpen.SquareAndCoproductCovers
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.AffineEtaleEnlargementOfOpen.Enlargement
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSectionsComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseOpenChartSubspace
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerAffineChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Embedded
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Local
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Topology.LocallyFinite
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.CodimensionZeroCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DimensionEtaleInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleSchematicLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Normalization
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import Preliminaries.Topology.Sober.SurjectionComponents
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicQuasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Preliminaries.SheavesOfModules.MeromorphicGenericPointDecomposition.Coproduct
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitOverComplement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealComplementChartOpen
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartOfOpenMorphismLift
public import Preliminaries.ModulesOnSites.LocallyBijective
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SpaceRationalFunctionChart
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Zero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishing
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.MoreOnFlatness.EssentialFinitePresentation
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullback
public import Mathlib
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Projective
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ComplexRank
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.UniversallyExact
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatFibre
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkFinitePresentation
public import SchemeTheory.Divisors.MorphismWeaklyAssociated.Pushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffinePushforwardQuasicoherent
public import SchemeTheory.Descent.AssociatedModule.SmallEtalePushforwardRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedPushforwardQuasicoherent
public import SchemeTheory.Divisors.RelativeWeakAssassin.FinitePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSharpBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.RelativelyPureModules
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackId
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.Schemes.Immersion.Monomorphism
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreInducing
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsInducingTransfer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Fibre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import SchemeTheory.GroupoidSchemes.OverField.GroupoidOfEquivalenceRelation
public import SchemeTheory.GroupoidSchemes.Stabilizer.FiniteFlatQuotientAffine
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.EtaleUniversallyBounded
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientFromPullback
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.Sites.Sieves.Functoriality
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Quot.PicardStackOpenInCoherentStack
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeIdEtaleChartTensor
public import SchemeTheory.Divisors.RelativeAssassin.TensorPullback
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatFiniteTypeModuleLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesTensorQuasicoherent
public import SchemeTheory.Schemes.AffineOpenSectionsBaseChange.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Divisors.AssociatedPoints.AffineLocalization
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Stalk
public import SchemeTheory.EtaleMorphismsOfSchemes.ElementaryNeighborhood.ProjectiveSectionsAlongFibre
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhoodFlatness
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Etale
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.Schemes.PullbackSections.Affine
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic
public import SchemeTheory.Schemes.BaseChange.Points
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DualNumber
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.CommutativeAlgebra.Module.Kaplansky
public import SchemeTheory.MoreOnFlatness.Etale.FlatFiniteTypeNeighborhood
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhood.ProjectiveSections05ID
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhood.ProjectiveSectionsFlatAtPoint
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.PointwiseOpenLocus
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.MorphismsOfSchemes.Etale.FiberMaximalIdeal
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.StalkFinitePresentation
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import SchemeTheory.MoreOnFlatness.Ideal.WeaklyAssociatedPrime.FlatFibreAtPrime
public import Preliminaries.CommutativeAlgebra.Flat.MittagLeffler
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullbackFibre
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartRestrictionFromSite
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatFiniteTypeModuleFibre
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModulePointChartIndependence
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteKernel
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeFromGlobalGenerators

/-!
# A flat morphism meeting the relative assassin separates

Let `Y` be an algebraic space over a scheme `S`, let `g : X' ⟶ X` be a flat morphism of
algebraic spaces over `Y` with `X` locally of finite type over `Y`, and let `F` be a finite
type quasi-coherent `𝒪_X`-module which is flat over `Y`.  Stacks 0CW6 asserts that if the
relative assassin `Ass_{X/Y}(F)` is contained in the image of `|X'|` then the canonical map

`F ⟶ g_*g^*F`

is injective, and remains injective after any base change.  This file proves **both
assertions**.

The canonical map is the unit of the adjunction `g^* ⊣ g_*` of Stacks 03LU,
`AlgebraicGeometry.Space.modulePullbackAdjunction`.  The relative assassin is
`AlgebraicGeometry.Space.relativeWeaklyAssociatedPoints` of Stacks 0CV0, which is the set the
source writes `Ass_{X/Y}(F)` whenever the fibres of `f` are locally Noetherian, as they are
here because `f` is locally of finite type (Stacks 0CUY).

## Implementation notes

**The argument.**  Let `K ⟶ F` be a submodule killed by the unit `F ⟶ g_*g^*F`.  Because the
unit is the unit of an adjunction, the composite `K ⟶ F ⟶ g_*g^*F` is adjunct to the pullback
`g^*K ⟶ g^*F` of the inclusion, so that composite vanishes exactly when `g^*K ⟶ g^*F` does;
this replaces the source's computation of the stalk of a direct image, which this development
does not have in a usable form (see below).  Flatness of `g` makes `g^*` left exact
(Stacks 04JC, `AlgebraicGeometry.Space.preservesMonomorphisms_modulePullback_of_isFlat`), so
`g^*K ⟶ g^*F` is a monomorphism as well as zero, whence `g^*K = 0`.

Reading that off the geometric stalks with the base-change formula of Stacks 05VQ,
`AlgebraicGeometry.Space.geometricModuleStalkPullbackIso`, gives
`𝒪_{X', x̄'} ⊗_{𝒪_{X, g ∘ x̄'}} K_{g ∘ x̄'} = 0` at every geometric point `x̄'` of `X'`.  The
homomorphism of étale local rings along a flat morphism is flat (Stacks 04NG) and local
(Stacks 08AH), hence faithfully flat, so Stacks 05CK —
`faithfullyFlat_tensor_mk_injective` — makes `K_{g ∘ x̄'} ⟶ 𝒪_{X', x̄'} ⊗ K_{g ∘ x̄'}`
injective and therefore `K_{g ∘ x̄'} = 0`.

A weakly associated point of `K` is weakly associated to `F` (Stacks 0CTZ,
`AlgebraicGeometry.Space.weaklyAssociatedPoints_subset_of_mono`), hence lies in
`Ass_{X/Y}(F)`, hence is the image of a point of `X'`; the geometric stalk of `K` above it
vanishes by the previous paragraph, while a weakly associated point lies in the support
(Stacks 0CTY) where the stalk at *every* geometric point above it is nonzero (Stacks 07TZ,
part (2)).  So `WeakAss(K) = ∅`, and `K = 0` by Stacks 0CU0.

Both of those last two steps are statements about a *quasi-coherent* module, and `K` — a
subsheaf of `F` cut out by a vanishing condition — is not one.  The reduction to a
quasi-coherent module is the source's own localisation, carried out in
`StacksFrontier.AlgebraicGeometry.Spaces.WeaklyAssociatedChartSectionVanishing` and applied here
as `AlgebraicGeometry.Space.eq_zero_of_forall_exists_subsingleton_geometricModuleStalk`: a
section of `K` over an étale chart `V` is a global section of the restriction of `K` to the
algebraic space `V` presents, the submodule of `F|_V` it generates is the image of a morphism
out of the structure sheaf and so is quasi-coherent unconditionally, and the two steps above are
taken there.  That is why the statements below carry no hypothesis on the kernel.

**Deviation: the module universe is the universe of the schemes.**  As everywhere in this
development, `AlgebraicGeometry.Space.Modules.{u, u}` is used rather than a free module
universe: the abelian structure, hence kernels, is available only there.  This is a
specialisation of the source statement, not a weakening of it.

**Two inputs that are not carried.**  Both are discharged from results of the library, so
neither appears in the statements.

* `WeakAss_X(F) ⊆ Ass_{X/Y}(F)`, which is Stacks 0CVL taken at `G = 𝒪_Y`, is
  `AlgebraicGeometry.Space.weaklyAssociatedPoints_subset_relativeWeaklyAssociatedPoints` below.
  The development's Stacks 0CVL,
  `AlgebraicGeometry.Space.weaklyAssociatedPoints_tensor_modulePullback_eq_inter_preimage` in
  `StacksFrontier.AlgebraicGeometry.Spaces.WeaklyAssociatedTensorPullbackFiniteType`, is
  unconditional — the pointwise Bourbaki formula of Stacks 0CVK it rests on is carried in its
  own generality as
  `AlgebraicGeometry.Space.isWeaklyAssociatedPoint_tensor_modulePullback_iff_of_finiteType` in
  `StacksFrontier.AlgebraicGeometry.Spaces.Flat.BourbakiFiniteTypePointwise` — and the
  specialisation to `G = 𝒪_Y` needs only that `F ⊗_{𝒪_X} f^*𝒪_Y ≅ F`, which is
  `AlgebraicGeometry.Space.modulePullbackUnitIso` of Stacks 03LU together with the right
  unitor.  It consumes the tag's hypotheses `hf` and `hF`, exactly as Stacks 0CVL does.
* `WeakAss(K) = ∅ → K = 0`, the substantive direction of Stacks 0CU0, is
  `AlgebraicGeometry.Space.isZero_of_weaklyAssociatedPoints_eq_empty` in
  `StacksFrontier.AlgebraicGeometry.Spaces.WeaklyAssociatedVanishingQuasicoherent`, for a
  quasi-coherent module.  Older notes in this development describing it as missing — "a
  nonempty support contains a weakly associated point" — predate that landing.

A further input, that every point of `|X'|` is the image of a geometric point of `X'`, is
*not* carried: it is proved here as
`AlgebraicGeometry.Space.exists_geometricPoint_liesOver`, Stacks 0486 with Stacks 04JW.  It is
needed because the support of Stacks 04KA is defined by nonvanishing of the stalk at *some*
geometric point above a point, so the argument has to produce a geometric point of `X'` over
the point of `|X'|` that the containment hypothesis supplies.  Its auxiliary declarations —
the algebraic closure of a field-valued point, as an object of the site and as a field-valued
point itself — restate a chain of `private` declarations of the same shape in
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Quotients.OrbitSpaces.InvarianceOnOrbits`,
which a
`private` name makes unusable from outside that file.

**Why the kernel is handled one section at a time.**  The kernel of the canonical map is *not* a
quasi-coherent module for a general flat `g`, so neither Stacks 0CU0 nor Stacks 07TZ(2) can be
applied to it, and the kernel clause of Stacks 03M1(3),
`AlgebraicGeometry.Space.isQuasicoherentOnSite_kernel_of_quasicoherent`, does not help: it asks
for *both* ends of the map to be quasi-coherent, and the target `g_*g^*F` is quasi-coherent only
by Stacks 03M9, for `g` quasi-compact and quasi-separated — hypotheses Stacks 0CW6 does not
have, and which this development carries only as the named property
`AlgebraicGeometry.Space.PushforwardPreservesQuasicoherence` or as the chartwise exact sequence
of `AlgebraicGeometry.Space.pushforward_isQuasicoherentOnSite_of_chartwiseKernel`.

The failure is genuine and not an artefact of this development.  Quasi-coherence of
`Ker(F → g_*g^*F)` on an affine étale chart `V = Spec A` amounts, through Stacks 03DX, to
injectivity of the flat base-change map `Γ(X'_V, g^*F) ⊗_A A' → Γ(X'_{V'}, g^*F)` along an
étale `A → A'`, and for `X'_V` neither quasi-compact nor quasi-separated that map need not be
injective: already for `A' = A_f` and `X'_V` an infinite disjoint union, annihilating a section
of each summand by a power of `f` needs no uniform exponent.

What is quasi-coherent is the submodule of `F` generated by *one* section over *one* chart, read
on that chart as an algebraic space (`AlgebraicGeometry.Space.chartSpace`,
`AlgebraicGeometry.Space.chartToSpace`), where the section is global: it is then the image of a
morphism out of the structure sheaf, and the image of a morphism of quasi-coherent modules is
quasi-coherent with no further hypothesis.  Nothing of the direct image is needed for that —
only the étale pullback, and the stalk hypothesis moves to the chart space along Stacks 05VN and
Stacks 0CUU.  That localisation is
`AlgebraicGeometry.Space.eq_zero_of_forall_exists_subsingleton_geometricModuleStalk` of
`StacksFrontier.AlgebraicGeometry.Spaces.WeaklyAssociatedChartSectionVanishing`, and it is what
makes the statements below carry nothing beyond the tag's own hypotheses.

**The base-change assertion.**  Stacks 0CW6 also asserts that the injection persists after an
arbitrary base change `Z ⟶ Y`, which the source deduces from the first half because the
containment hypothesis survives base change (Stacks 0CW2,
`AlgebraicGeometry.Space.relativeWeaklyAssociatedPoints_baseChange_subset_range` in
`StacksFrontier.AlgebraicGeometry.Divisors.MorphismWeaklyAssociated.SpaceBaseChange`).  That
deduction is carried out below in
`AlgebraicGeometry.Space.mono_unit_baseChange_of_relativeWeaklyAssociatedPoints_subset_range`:
besides Stacks 0CW2 it uses the stability under base change of local finite type (Stacks 03XH),
of flatness of `g` (Stacks 03MO), of quasi-coherence (Stacks 03GA) and finite type
(Stacks 03DL(5)) of the module, and of flatness of the module over the target (Stacks 05VW).
All six are in the library; the base changes are presented by cartesian squares, `X_Z` as `X ×_Y Z`
and `X'_Z` as `X_Z ×_X X'`, as the source's proof presents them.

## References

* [Stacks Project, Tag 0CW6](https://stacks.math.columbia.edu/tag/0CW6)
* [Stacks Project, Tag 0CU0](https://stacks.math.columbia.edu/tag/0CU0)
* [Stacks Project, Tag 0CTZ](https://stacks.math.columbia.edu/tag/0CTZ)
* [Stacks Project, Tag 0CTY](https://stacks.math.columbia.edu/tag/0CTY)
* [Stacks Project, Tag 0CUU](https://stacks.math.columbia.edu/tag/0CUU)
* [Stacks Project, Tag 0CVL](https://stacks.math.columbia.edu/tag/0CVL)
* [Stacks Project, Tag 0CVK](https://stacks.math.columbia.edu/tag/0CVK)
* [Stacks Project, Tag 0CW2](https://stacks.math.columbia.edu/tag/0CW2)
* [Stacks Project, Tag 05CK](https://stacks.math.columbia.edu/tag/05CK)
* [Stacks Project, Tag 05VN](https://stacks.math.columbia.edu/tag/05VN)
* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
* [Stacks Project, Tag 05VW](https://stacks.math.columbia.edu/tag/05VW)
* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 03MO](https://stacks.math.columbia.edu/tag/03MO)
* [Stacks Project, Tag 03XH](https://stacks.math.columbia.edu/tag/03XH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The abelian structure of the `𝒪_X`-modules with sections in the universe of the schemes,
written out instead of being found by instance search.

It is the term instance search returns, namely `SheafOfModules.instAbelian` fed the two
sheafification instances of
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian`, so nothing
is changed by using it.  The search itself is unusable in a file importing
`StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentKernelsAndCokernels`, as this one does: the
two sheafification instances it declares for every universe of module sections containing the
objects of the site have a universe parameter occurring only inside a `max`, so matching them
against a goal at the universe of the schemes leaves an unsolvable universe constraint
postponed rather than failing.

This restates, under a name of its own, the `private` declaration of the same shape in
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkExactness`. -/
@[instance_reducible] noncomputable def spaceModulesAbelianWrittenOut
    (X : AlgebraicSpaces B S hS) : Abelian (Modules.{u, u} B S hS X.1 X.2) :=
  @SheafOfModules.instAbelian _ _ _ _ (smallEtaleRingedSite_hasSheafify B S hS X.1 X.2)
    (smallEtaleRingedSite_wEqualsLocallyBijective B S hS X.1 X.2)

attribute [local instance 10000] spaceModulesAbelianWrittenOut

/-! ### Every point of an algebraic space lies under a geometric point -/

section GeometricLift

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The field extension from the field of a field-valued point to its algebraic closure. -/
noncomputable abbrev algClosureSpecMapOfFieldValuedPoint (q : FieldValuedPoint B S hS F) :
    Spec (.of (AlgebraicClosure q.carrier)) ⟶ Spec (.of q.carrier) :=
  Spec.map (CommRingCat.ofHom (algebraMap q.carrier (AlgebraicClosure q.carrier)))

/-- The object of the site given by the algebraic closure of the field of a field-valued
point, over the base through the point's own structure morphism. -/
noncomputable abbrev algClosureSiteObjectOfFieldValuedPoint (q : FieldValuedPoint B S hS F) :
    BigFppfOver B S hS :=
  Over.mk (⟨algClosureSpecMapOfFieldValuedPoint B S hS q ≫ q.toBase⟩ :
    B.obj (contains_spec_algClosure q) ⟶ B.obj hS)

/-- The field extension to the algebraic closure, as a morphism of the objects of the site. -/
noncomputable def algClosureHomOfFieldValuedPoint (q : FieldValuedPoint B S hS F) :
    algClosureSiteObjectOfFieldValuedPoint B S hS q ⟶ q.siteObject B S hS F :=
  Over.homMk (⟨algClosureSpecMapOfFieldValuedPoint B S hS q⟩ :
    B.obj (contains_spec_algClosure q) ⟶ B.obj q.contained) rfl

/-- The restriction of a field-valued point to an algebraic closure of its field. -/
noncomputable def algClosurePointOfFieldValuedPoint (q : FieldValuedPoint B S hS F) :
    FieldValuedPoint B S hS F where
  carrier := AlgebraicClosure q.carrier
  contained := contains_spec_algClosure q
  toBase := algClosureSpecMapOfFieldValuedPoint B S hS q ≫ q.toBase
  value := F.map (algClosureHomOfFieldValuedPoint B S hS q).op q.value

/-- **Every point of an algebraic space is the image of a geometric point**: a field-valued
representative of it is dominated by its restriction to an algebraic closure of its field,
which is a geometric point by construction and defines the same point.

This is Stacks 0486 together with Stacks 04JW, in the form the argument below needs: the
support of Stacks 04KA is defined by nonvanishing of the stalk at *some* geometric point above
a point, so a geometric point above a given point has to be produced. -/
theorem exists_geometricPoint_liesOver (x : points B S hS F) :
    ∃ xbar : GeometricPoint B S hS F, xbar.LiesOver x := by
  obtain ⟨q, rfl⟩ := Quot.exists_rep x
  refine ⟨⟨algClosurePointOfFieldValuedPoint B S hS q,
    AlgebraicClosure.isAlgClosed q.carrier⟩, ?_⟩
  exact FieldValuedPoint.class_eq_class_of_hasCommonExtension B S hS F
    ⟨algClosurePointOfFieldValuedPoint B S hS q, FieldValuedPoint.dominates_refl B S hS F _,
      ⟨algClosureHomOfFieldValuedPoint B S hS q, rfl⟩⟩

end GeometricLift

end AlgebraicGeometry.Space

end
