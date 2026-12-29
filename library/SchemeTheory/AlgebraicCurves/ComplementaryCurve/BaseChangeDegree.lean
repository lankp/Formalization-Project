/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/ComplementaryCurve/BaseChangeDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Varieties.CurveLocalRing.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Basic
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.Varieties.Smooth.Regular
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import SchemeTheory.PicardSchemesOfCurves.Curves.GenusCurve.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Reduced
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientBijective
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import Preliminaries.Topology.Dimension.Equidimensional
public import Mathlib.Topology.JacobsonSpace
public import Preliminaries.Topology.Dimension.DimensionLEOne
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Irreducible
public import Mathlib.RingTheory.Jacobson.Ring
public import SchemeTheory.AlgebraicCurves.ComplementaryCurve.IntersectionNodes
public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.TensorPower.Symmetric
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Evaluation
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.DimensionTheorem
public import Mathlib.Algebra.Module.LocalizedModule.Exact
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
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.Artinian.Basic
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support
public import Preliminaries.CommutativeAlgebra.Localization.FractionRing
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
public import Preliminaries.CommutativeAlgebra.Separable.Defs
public import Preliminaries.CommutativeAlgebra.Separable.TFAE
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.CoefficientRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.PowerSeriesRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.RegularSubring
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.RingTheory.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.GoodElement
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DimensionDrop
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.RegularSequenceExtension
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import Preliminaries.CommutativeAlgebra.Support.Basic
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Preliminaries.MoreOnAlgebra.LocalRings.SquareZeroLifting
public import Preliminaries.MoreOnAlgebra.LocalRings.ArtinianSmallExtensions
public import Preliminaries.MoreOnAlgebra.LocalRings.LiftingCriterion
public import Preliminaries.MoreOnAlgebra.LocalRings.CoefficientFieldsAndRegularity
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Preliminaries.CommutativeAlgebra.CohenRing
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.SystemOfParameters
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.RegularIsQuasiRegular
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.QuotientByPrefix
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.FlatBaseChangeAndLocalConverse
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.SpreadToStandardOpen
public import Preliminaries.CommutativeAlgebra.Depth.AlgebraMap
public import Preliminaries.CommutativeAlgebra.MvPowerSeries.RegularLocal
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import SchemeTheory.AlgebraicCurves.NodeStalkCharacterization
public import SchemeTheory.Varieties.Geometric.GaloisInvariantClosed
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.PiTensorProduct
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.Adjoin.Field
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Polynomial.Subring
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.MoreOnAlgebra.Variety.CompleteLocal.StrictlyHenselian
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.ProductOfDomains
public import Preliminaries.CommutativeAlgebra.Nagata.Defs
public import Preliminaries.CommutativeAlgebra.Nagata.IntegralClosure
public import Preliminaries.CommutativeAlgebra.Nagata.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Noetherian.Spec
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Criteria
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.EtaleSection
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.QuasiFiniteSplit
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.ArtinianIdempotents
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.ProductOfLocalRings
public import Preliminaries.CommutativeAlgebra.NoetherNormalization.Basic
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.KrullDimension.Regular
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.CommutativeAlgebra.Nagata.CompleteLocalRing
public import Preliminaries.MoreOnAlgebra.Variety.DeltaInvariant.Henselization
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.CuttingByNonzerodivisor
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.MinimalPrimes
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.NagataDomain
public import Mathlib.RingTheory.FiniteType
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotEquivMapPow
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.PrincipalLocalization
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.AdicCompletion
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingModuleProperties.MonoidalStructure
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.SmulTopPow
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Abel
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.AdicCompletion.OfTensorProductBijective
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteAlgebra
public import Preliminaries.CommutativeAlgebra.DimensionFormula.OneGeneratorStep
public import Preliminaries.CommutativeAlgebra.DimensionFormula.GeneratorInduction
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Stability
public import Preliminaries.CommutativeAlgebra.KrullDimension.IntegralExtension
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Data.Finset.Card
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.QuasiFinite.Weakly
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.Support
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.CommutativeAlgebra.Flat.NormalFibres
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TensorProduct
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.FlatnessAndReducedness
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.MoreOnAlgebra.Branches.Completion.BranchCounts
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite
public import SchemeTheory.Varieties.Geometrically.FaithfullyFlatStalk
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.Varieties.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Data.Fintype.Option
public import Mathlib.FieldTheory.PurelyInseparable.Tower
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Basic
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic
public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Preliminaries.CommutativeAlgebra.Separable.Basic
public import SchemeTheory.MorphismsOfSchemes.BirationalDenseOpenIso.Basic
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import SchemeTheory.Varieties.NormalizationFieldExtension.Basic
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Reduction
public import SchemeTheory.MorphismsOfSchemes.NormalizationBirational.Basic
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange
public import SchemeTheory.Varieties.FindingAffineOpens.OpenImmersionCriterion
public import SchemeTheory.Varieties.GeometricFieldChange.QuasiFiniteCodimensionOne
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Normalization.Relative
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Preliminaries.Topology.Irreducible.GenericPoints
public import SchemeTheory.Schemes.BaseChange.Points
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing
public import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.SurjectiveOnStalks
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.Localization.Ideal
public import SchemeTheory.MorphismsOfSchemes.Normalization.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.Ideal.GoingUp
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.UniversalProperty
public import SchemeTheory.Varieties.Curve.Normalization
public import SchemeTheory.Varieties.Defs.Basic
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.Topology.KrullDimension
public import SchemeTheory.Descent.EtaleLocal.Fiber
public import SchemeTheory.MorphismsOfSchemes.Etale.FiberMaximalIdeal
public import SchemeTheory.MoreOnMorphisms.AffineBaseChange
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.Varieties.Defs.Dimension.Formula
public import Mathlib.RingTheory.TensorProduct.Quotient
public import SchemeTheory.Divisors.NoEmbeddedPoints
public import Mathlib.Algebra.Category.Ring.Constructions
public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationMinimalPrimes
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import SchemeTheory.Varieties.Geometrically.PullbackStalk
public import SchemeTheory.Varieties.Geometrically.Regular
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.Basic
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.FieldExtension
public import Preliminaries.MoreOnAlgebra.GeometricallyRegular.FormalSmoothness
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TFAE
public import Preliminaries.MoreOnAlgebra.RegularRingHom
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import Mathlib.RingTheory.Discriminant
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import SchemeTheory.Varieties.RationalMap.MaximalIdealFieldChange
public import SchemeTheory.AlgebraicCurves.VanishingResults.AutomaticProperties
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Abelian
public import SchemeTheory.Varieties.Cohomology.ZeroDimensionalSupport.Vanishing
public import SchemeTheory.CohomologyOfSchemes.AffineMorphismEuler.Basic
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
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.AlgebraicCurves.GenusCurve.CohomologyComparison
public import SchemeTheory.Varieties.EulerCharAdditivity.Basic
public import SchemeTheory.Schemes.QuasiCoherent.PushforwardAffine
public import SchemeTheory.Varieties.EulerChar.CohomologyComparison
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import SchemeTheory.AlgebraicCurves.VanishingResults.DualizingExtension
public import SchemeTheory.CohomologyOfSchemes.FiniteSurjectiveCoherentSupport.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import Mathlib.CategoryTheory.MorphismProperty.Concrete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import SchemeTheory.Descent.LocalOnSource.LargestOpen
public import Mathlib.RingTheory.Nullstellensatz
public import SchemeTheory.Descent.EtaleLocal.Criterion
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.FieldTheory.PrimeField
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Preliminaries.CommutativeAlgebra.Artinian.FiniteType
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.MorphismsOfSchemes.Smooth.AtPoint
public import SchemeTheory.MorphismsOfSchemes.Smooth.EtaleAffineSpace
public import Mathlib.RingTheory.Unramified.Finite
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
public import Mathlib.RingTheory.Smooth.Kaehler
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.Data.ENat.BigOperators
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Homology.HomologySequence
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Dimension
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Topology.LocallyFinite
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.HopkinsLevitzki
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import SchemeTheory.Divisors.Chow.ZeroSchemePullback.ZeroSchemeIdeal
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.LocalEquation
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Divisors.Chow.ZeroSchemePullback.Factorization
public import SchemeTheory.Divisors.RegularImmersion.FlatAtDivisor
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.SheavesOfModules.StalkTensorRing
public import SchemeTheory.ConstructionsOfSchemes.F6Rank89.IdealSheafStalk
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.Algebra.Category.AlgCat.FilteredColimits
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.Unramified.Basic
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.Criteria
public import Preliminaries.CommutativeAlgebra.GeometricallyIntegral.Defs
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Preliminaries.CommutativeAlgebra.HenselizationUniverse.StrictTensorProduct
public import Preliminaries.CommutativeAlgebra.Smooth.Reduced
public import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.PowerConditions
public import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.BaseChange
public import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.GenerationCriteria
public import Preliminaries.CommutativeAlgebra.Etale.LocalStructure
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Preliminaries.Topology.Dimension.Krull
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GermPropertyAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.UnibranchCriteria
public import SchemeTheory.MorphismsOfSchemes.Smooth.FibreRegularity
public import Mathlib.RingTheory.LocalRing.Basic
public import Preliminaries.CommutativeAlgebra.Nagata.MonogenicN1
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Fibre
public import SchemeTheory.MorphismsOfSchemes.Normalization.FlatCodimensionZero
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.MorphismsOfSchemes.SingularLocus.JTwoCriteria
public import SchemeTheory.PropertiesOfSchemes.NagataNormalization.LocalProperty
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme
public import Preliminaries.MoreOnAlgebra.Derivation.Regularity
public import SchemeTheory.Varieties.Smooth.RegularStalk
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.ClosedPointRegularity
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.LocalDimensionCriterion
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.FieldExtension
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Regular
public import SchemeTheory.Varieties.Geometrically.ReducedBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
public import Mathlib.Topology.NoetherianSpace
public import SchemeTheory.Varieties.Geometrically.ReducedGenericPoints
public import Preliminaries.CommutativeAlgebra.FormallySmooth.Field
public import Preliminaries.MoreOnAlgebra.Catenary.Formal
public import Preliminaries.MoreOnAlgebra.Dualizing.FlatLocalGorenstein
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinRegularElement
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinTransport
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import SchemeTheory.MorphismsOfSchemes.Integral.GoingDownNormal
public import SchemeTheory.Varieties.ProperGeomConnected.Basic
public import SchemeTheory.Varieties.ProperSectionsGeom.ReducedSections

/-!
# The degree of a closed subscheme is unchanged by extension of the ground field

Let `k` be a field, let `f : X ⟶ Spec k` be a scheme over `k`, and let `I` be an ideal sheaf on
`X`, cutting out a closed subscheme `C ⊆ X`.  The *degree* of `C` is `h⁰(C, 𝒪_C)`, the dimension
over `k` of the degree-zero cohomology of its structure sheaf; this is the quantity the curve
files of this directory call the degree of an intersection, and
`DCAG.Curves.finrank_structureSheafCohomology_zero_sup_complementaryCurveIdeal_eq_sum` is an
example of a statement about it.

For a field extension `K/k` the inverse image `C_K ⊆ X_K` of `C` in the base change is cut out by
`AlgebraicGeometry.Scheme.IdealSheafData.comap`, and its degree over `K` is the degree of `C` over
`k`:

`h⁰(C_K, 𝒪_{C_K}) = h⁰(C, 𝒪_C)`.

## Main results

* `AlgebraicGeometry.finrank_structureSheafCohomology_zero_eq_finrank_globalSections`: **`h⁰` is
  the dimension of the ring of global functions**, for the `k`-algebra structure the structure
  morphism induces.  This is the bridge between the two presentations of `h⁰` in the tree, and is
  what lets a statement about `AlgebraicGeometry.structureSheafCohomology` be proved from one
  about `Γ(X, ⊤)`.

## Implementation notes

The content is already available for global sections:
`AlgebraicGeometry.finrank_globalSections_baseChange` says that
`dim_K Γ(X_K, 𝒪_{X_K}) = dim_k Γ(X, 𝒪_X)` for a quasi-compact quasi-separated `X` over `k`.
Two things are needed to reach the statement above.

*Changing presentation.* `AlgebraicGeometry.structureSheafCohomology` in degree zero has the same
dimension as the ring of global functions, by
`AlgebraicGeometry.structureSheafCohomologyIsoCohomologyOverField` followed by
`AlgebraicGeometry.finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections`.  This is the
lemma `finrank_structureSheafCohomology_zero_eq_finrank_globalSections` below, applied
once over `k` and once over `K`.  The `k`-module structure on `Γ(X, ⊤)` in play throughout is the
one the structure morphism induces, `((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra`,
introduced by `letI` inside the statements exactly as the consumed lemmas introduce it; matching
those instances syntactically is the only friction in the argument.

*Producing the square.* `AlgebraicGeometry.finrank_globalSections_baseChange` is applied not to
the base-change square of `X` but to the base-change square of `C`, which has to be built.
`AlgebraicGeometry.Scheme.IdealSheafData.comapIso` exhibits `C_K` as `X_K ×_X C`, so
`(I.comap p).subschemeι` is a pullback of `I.subschemeι` along `p`; pasting that square
vertically onto the base-change square of `X` with `CategoryTheory.IsPullback.paste_vert` turns
the comparison morphism `C_K ⟶ C` into a pullback of `I.subschemeι ≫ f` along `Spec K ⟶ Spec k`,
which is the input the global-sections statement wants.

Quasi-compactness and quasi-separatedness are hypothesised on the composite
`I.subschemeι ≫ f` — that is, on `C` over `k`, not on `X` over `k` — because that is the morphism
the global-sections statement is applied to.  No properness and no finiteness: if the degree of
`C` is infinite both sides are `0` by the convention of `Module.finrank`, and the equality still
holds.

## References

* [Stacks Project, Tag 0C4J](https://stacks.math.columbia.edu/tag/0C4J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **`h⁰` is the dimension of the ring of global functions.**  The degree-zero
`AlgebraicGeometry.structureSheafCohomology` of a scheme over a field has the same dimension as
its ring of global functions, for the algebra structure the structure morphism induces.

This is `AlgebraicGeometry.structureSheafCohomologyIsoCohomologyOverField` in degree zero composed
with `AlgebraicGeometry.finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections`. -/
theorem finrank_structureSheafCohomology_zero_eq_finrank_globalSections
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
    Module.finrank k (structureSheafCohomology f 0) = Module.finrank k Γ(X, ⊤) :=
  let : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  ((structureSheafCohomologyIsoCohomologyOverField k f 0).toLinearEquiv.finrank_eq).trans
    (finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k f)

end AlgebraicGeometry

end
