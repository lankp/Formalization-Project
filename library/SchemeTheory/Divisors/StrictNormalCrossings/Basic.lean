/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Order.KrullDimension
public import Preliminaries.CommutativeAlgebra.KrullDimension.SystemOfParameters.Regular
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.StrictNormalCrossings.Defs
public import SchemeTheory.PropertiesOfSchemes.Regular
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Unramified
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Morphisms.Differentials.FiniteType
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.TestModuleStalk
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.IdealSheafStalk
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Group.Subgroup.Even
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.TFAE
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.CardinalEmb
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.PurelyInseparable.Tower
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.SuccPred.Nat
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Adjoin.Field
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Extension.Cotangent.Basic
import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Subring
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.QuasiFinite.Weakly
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.PurelyInseparable
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.Quotient
import Mathlib.RingTheory.Spectrum.Maximal.Basic
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.SurjectiveOnStalks
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Irreducible
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sheaves.Init
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.Sheaves.Stalks
import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteAlgebra
import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
import Preliminaries.CommutativeAlgebra.AdicCompletion.OfTensorProductBijective
import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotEquivMapPow
import Preliminaries.CommutativeAlgebra.AdicCompletion.SmulTopPow
import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.CuttingByNonzerodivisor
import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.MinimalPrimes
import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.NagataDomain
import Preliminaries.CommutativeAlgebra.Artinian.Basic
import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DepthCoheight
import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DimensionDrop
import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.GoodElement
import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.RegularSequenceExtension
import Preliminaries.CommutativeAlgebra.CohenRing
import Preliminaries.CommutativeAlgebra.CompleteIntersection.Smooth
import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.CoefficientRing
import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.PowerSeriesRing
import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.RegularSubring
import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Noetherian.FGMaximalIdeal
import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Noetherian.FiniteProduct
import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Noetherian.LeadingTerm
import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Regular
import Preliminaries.CommutativeAlgebra.Depth.AlgebraMap
import Preliminaries.CommutativeAlgebra.Depth.Criteria
import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
import Preliminaries.CommutativeAlgebra.Depth.Dimension
import Preliminaries.CommutativeAlgebra.Depth.FlatLocalHom
import Preliminaries.CommutativeAlgebra.DimensionFormula.GeneratorInduction
import Preliminaries.CommutativeAlgebra.DimensionFormula.OneGeneratorStep
import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
import Preliminaries.CommutativeAlgebra.Flat.NormalFibres
import Preliminaries.CommutativeAlgebra.FormallySmooth.Field
import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Defs
import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TensorProduct
import Preliminaries.CommutativeAlgebra.GeometricallyReduced.Basic
import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TFAE
import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct
import Preliminaries.CommutativeAlgebra.GeometricallyRegular.Defs
import Preliminaries.CommutativeAlgebra.GeometricallyRegular.FieldExtension
import Preliminaries.CommutativeAlgebra.Henselian.Criteria
import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.ArtinianIdempotents
import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.EtaleSection
import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.ProductOfLocalRings
import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.QuasiFiniteSplit
import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Existence
import Preliminaries.CommutativeAlgebra.Henselian.HenselizationMinimalPrimes
import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite
import Preliminaries.CommutativeAlgebra.HilbertSamuel.Dimension
import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support
import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
import Preliminaries.CommutativeAlgebra.IntegrallyClosed.ProductOfDomains
import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Stability
import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
import Preliminaries.CommutativeAlgebra.KrullDimension.IntegralExtension
import Preliminaries.CommutativeAlgebra.Length.FlatLocalHom
import Preliminaries.CommutativeAlgebra.LocalCompleteIntersection.FlatAscent
import Preliminaries.CommutativeAlgebra.Localization.FractionRing
import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingModuleProperties.MonoidalStructure
import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
import Preliminaries.CommutativeAlgebra.Module.IdealSmulTop
import Preliminaries.CommutativeAlgebra.MvPowerSeries.Noetherian
import Preliminaries.CommutativeAlgebra.MvPowerSeries.RegularLocal
import Preliminaries.CommutativeAlgebra.Nagata.CompleteLocalRing
import Preliminaries.CommutativeAlgebra.Nagata.Defs
import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
import Preliminaries.CommutativeAlgebra.Nagata.IntegralClosure
import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme
import Preliminaries.CommutativeAlgebra.Nagata.QuasiFinite
import Preliminaries.CommutativeAlgebra.NoetherNormalization.Basic
import Preliminaries.CommutativeAlgebra.Noetherian.Spec
import Preliminaries.CommutativeAlgebra.NormTrace
import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
import Preliminaries.CommutativeAlgebra.RegularLocalRing.ParameterProduct
import Preliminaries.CommutativeAlgebra.RegularLocalRing.SystemOfParameters
import Preliminaries.CommutativeAlgebra.RegularRing.Defs
import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
import Preliminaries.CommutativeAlgebra.Separable.Basic
import Preliminaries.CommutativeAlgebra.Separable.Defs
import Preliminaries.CommutativeAlgebra.Separable.PerfectField
import Preliminaries.CommutativeAlgebra.Separable.TFAE
import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.FlatBaseChangeAndLocalConverse
import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.QuotientByPrefix
import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.RegularIsQuasiRegular
import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.SpreadToStandardOpen
import Preliminaries.CommutativeAlgebra.Serre.Criterion
import Preliminaries.CommutativeAlgebra.Serre.Reduced
import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
import Preliminaries.CommutativeAlgebra.Smooth.Normal
import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.ClosedPointRegularity
import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.LocalDimensionCriterion
import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
import Preliminaries.CommutativeAlgebra.Support.Basic
import Preliminaries.CommutativeAlgebra.Support.Finite
import Preliminaries.CommutativeAlgebra.Syntomic.Defs
import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
import Preliminaries.CommutativeAlgebra.Tor.Balancing.Horseshoe
import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
import Preliminaries.CommutativeAlgebra.Tor.Balancing.TorShift
import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
import Preliminaries.DividedPowerAlgebra.TateResolution.Basic
import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomial
import Preliminaries.DividedPowerAlgebra.TateResolution.Homology.GradedAlgebra
import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.DirectLimit
import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence
import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.FiniteVariable
import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.OneVariableLift
import Preliminaries.DividedPowerAlgebra.TateResolution.SquareZeroLiftStage
import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.MappingProperty
import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.MixedStage
import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.Presentation
import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
import Preliminaries.MoreOnAlgebra.Branches.Completion.BranchCounts
import Preliminaries.MoreOnAlgebra.Branches.Completion.PuncturedSpectrum
import Preliminaries.MoreOnAlgebra.Catenary.Formal
import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
import Preliminaries.MoreOnAlgebra.Concatenation.GeneratorIndependence
import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularAppend
import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularQuotient
import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import Preliminaries.MoreOnAlgebra.Derivation.Regularity
import Preliminaries.MoreOnAlgebra.Descent
import Preliminaries.MoreOnAlgebra.Dualizing.FlatLocalGorenstein
import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinRegularElement
import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinTransport
import Preliminaries.MoreOnAlgebra.Fitting.Basic
import Preliminaries.MoreOnAlgebra.FlatQuotient
import Preliminaries.MoreOnAlgebra.GeometricallyRegular.FormalSmoothness
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.FlatnessAndReducedness
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
import Preliminaries.MoreOnAlgebra.IPowerTorsion
import Preliminaries.MoreOnAlgebra.Ideal
import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
import Preliminaries.MoreOnAlgebra.LocalRings.ArtinianSmallExtensions
import Preliminaries.MoreOnAlgebra.LocalRings.CoefficientFieldsAndRegularity
import Preliminaries.MoreOnAlgebra.LocalRings.LiftingCriterion
import Preliminaries.MoreOnAlgebra.LocalRings.SquareZeroLifting
import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.AdicCompletion
import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.PrincipalLocalization
import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
import Preliminaries.MoreOnAlgebra.Localization.Idempotent
import Preliminaries.MoreOnAlgebra.Perfect.FibreDescent
import Preliminaries.MoreOnAlgebra.Perfect.Module
import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
import Preliminaries.MoreOnAlgebra.RegularRingHom
import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Quasiregular
import Preliminaries.MoreOnAlgebra.Variety.CompleteLocal.StrictlyHenselian
import Preliminaries.MoreOnAlgebra.Variety.DeltaInvariant.Henselization
import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
import Preliminaries.Tags.StacksAttribute
import Preliminaries.Topology.Dimension.DimensionLEOne
import Preliminaries.Topology.Dimension.Equidimensional
import Preliminaries.Topology.Dimension.Krull
import Preliminaries.Topology.Dimension.LocalKrullDim
import Preliminaries.Topology.Irreducible.GenericPoints
import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange
import SchemeTheory.AlgebraicCurves.JacobianCriterion
import SchemeTheory.AlgebraicCurves.NodalUnramifiedSingularSubscheme
import SchemeTheory.AlgebraicCurves.NodeStalkCharacterization
import SchemeTheory.AlgebraicCurves.NodeStalkCompleteIntersection
import SchemeTheory.AlgebraicCurves.UniformizerDifferential
import SchemeTheory.AlgebraicCurves.Variety.Curve.RamificationAlgebraicClosure
import SchemeTheory.ConstructionsOfSchemes.Nagata
import SchemeTheory.Descent.EtaleLocal.Fiber
import SchemeTheory.Divisors.FittingIdeals.RelativeDifferentialsStalk
import SchemeTheory.Divisors.Meromorphic.FittingIdeals
import SchemeTheory.Divisors.NoEmbeddedPoints
import SchemeTheory.Divisors.StalkLocallyPrincipal
import SchemeTheory.Divisors.StrictNormalCrossings.Component
import SchemeTheory.Divisors.StrictNormalCrossings.StalkIdeal
import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange
import SchemeTheory.MoreOnMorphisms.AffineBaseChange
import SchemeTheory.MoreOnMorphisms.Basic
import SchemeTheory.MoreOnMorphisms.FibreStalk
import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation
import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
import SchemeTheory.MorphismsOfSchemes.BirationalDenseOpenIso.Basic
import SchemeTheory.MorphismsOfSchemes.Differentials.BaseChange
import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
import SchemeTheory.MorphismsOfSchemes.Etale.Basic
import SchemeTheory.MorphismsOfSchemes.Etale.FiberMaximalIdeal
import SchemeTheory.MorphismsOfSchemes.EtaleBasics.NormalCrossings.StalkIdeal
import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
import SchemeTheory.MorphismsOfSchemes.Normalization.Affine
import SchemeTheory.MorphismsOfSchemes.Normalization.Relative
import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
import SchemeTheory.MorphismsOfSchemes.Normalization.Stalk
import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing
import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Reduction
import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.UniversalProperty
import SchemeTheory.MorphismsOfSchemes.NormalizationBirational.Basic
import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
import SchemeTheory.MorphismsOfSchemes.SingularLocus.JTwoCriteria
import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Basic
import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
import SchemeTheory.MorphismsOfSchemes.Unramified.Local
import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.FieldExtension
import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Regular
import SchemeTheory.PropertiesOfSchemes.NagataNormalization.LocalProperty
import SchemeTheory.PropertiesOfSchemes.Normal
import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic
import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
import SchemeTheory.Schemes.BaseChange.Points
import SchemeTheory.Schemes.Perfect.BaseChangeStalk
import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
import SchemeTheory.Varieties.ClosedPointFinrank
import SchemeTheory.Varieties.ComponentMultiplicity.Basic
import SchemeTheory.Varieties.Curve.Normalization
import SchemeTheory.Varieties.Defs.Basic
import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
import SchemeTheory.Varieties.Defs.Dimension.Formula
import SchemeTheory.Varieties.FindingAffineOpens.OpenImmersionCriterion
import SchemeTheory.Varieties.Geometric.GaloisInvariantClosed
import SchemeTheory.Varieties.GeometricFieldChange.QuasiFiniteCodimensionOne
import SchemeTheory.Varieties.Geometrically.FaithfullyFlatStalk
import SchemeTheory.Varieties.Geometrically.PullbackStalk
import SchemeTheory.Varieties.Geometrically.Reduced
import SchemeTheory.Varieties.Geometrically.ReducedBaseChange
import SchemeTheory.Varieties.Geometrically.ReducedGenericPoints
import SchemeTheory.Varieties.Geometrically.Regular
import SchemeTheory.Varieties.NormalizationBaseChange.Basic
import SchemeTheory.Varieties.NormalizationFieldExtension.Basic
import SchemeTheory.Varieties.ProperSectionsGeom.Separable
import SchemeTheory.Varieties.RationalMap.MaximalIdealFieldChange
import SchemeTheory.Varieties.SeparatingPointsTangentVectors.Basic
import SchemeTheory.Varieties.Smooth.Regular
import SchemeTheory.Varieties.Smooth.RegularStalk
import SchemeTheory.Varieties.Smooth.SmoothLocus

/-!
# The local equations of a strict normal crossings divisor

Let `Y` be a regular Noetherian scheme.  A reduced divisor on `Y` is given by the set `T` of the
generic points of its components.

## Main results

* `AlgebraicGeometry.hasStrictNormalCrossingsSupport_iff`: it is a strict normal crossings divisor
  if and only if, at every point, the components through this point have local equations which form
  part of a regular system of parameters.
* `AlgebraicGeometry.HasStrictNormalCrossingsSupport.mono`: a reduced divisor whose support is
  contained in a strict normal crossings divisor is a strict normal crossings divisor.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 9.5 (2).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 00NQ, 0AG0, 0AG8 and 0BI9.
-/

public section

open CategoryTheory TopologicalSpace Order IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace AlgebraicGeometry

variable {Y : Scheme.{u}} [IsNoetherian Y] {T : Set Y} {Z : Closeds Y}

/-- A reduced divisor on a Noetherian scheme has only finitely many components. -/
theorem finite_of_coe_eq_biUnion_closure (hT : ∀ t ∈ T, coheight t = 1)
    (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) : T.Finite := by
  obtain ⟨S, hS, hcl, hirr, hZS⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible Z.isClosed
  have := hS.to_subtype
  refine (Set.finite_range fun C : S ↦ (hirr C C.2).genericPoint).subset fun t ht ↦ ?_
  have htZ : t ∈ (Z : Set Y) := hZ ▸ Set.mem_biUnion ht (subset_closure rfl)
  obtain ⟨C, hC, htC⟩ := Set.mem_sUnion.1 (hZS ▸ htZ)
  have hg := (hirr C hC).isGenericPoint_genericPoint (hcl C hC)
  have hgZ : (hirr C hC).genericPoint ∈ (Z : Set Y) := hZS ▸ Set.mem_sUnion.2 ⟨C, hC, hg.mem⟩
  obtain ⟨t', ht', hs⟩ := Set.mem_iUnion₂.1 (hZ ▸ hgZ)
  have hs' := specializes_iff_mem_closure.2 hs
  have hgt := hg.specializes htC
  obtain rfl := eq_of_specializes_of_coheight_le_one (hs'.trans hgt) (hT _ ht').ge (hT _ ht).le
  exact ⟨⟨C, hC⟩, (hgt.antisymm hs').eq⟩

/-- The components of `Z` through `y` have local equations at `y` which form part of a regular
system of parameters `rs` of the local ring: the embedding `e` chooses a member of `rs` for every
component. -/
private theorem exists_embedding_of_hasStrictNormalCrossingsSupport
    (hT : ∀ t ∈ T, coheight t = 1) (hfin : T.Finite) (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t})
    (h : HasStrictNormalCrossingsSupport Z) {y : Y} (hy : y ∈ Z) :
    ∃ (rs : List (Y.presheaf.stalk y)) (e : {t : T // t.1 ⤳ y} ↪ Fin rs.length),
      IsRegularSystemOfParametersList rs ∧ ∀ t : {t : T // t.1 ⤳ y},
        IdealSheafData.stalk (vanishingIdeal ⟨closure {t.1.1}, isClosed_closure⟩) y =
          Ideal.span {rs.get (e t)} := by
  have := hfin.to_subtype
  have := Fintype.ofFinite {t : T // t.1 ⤳ y}
  obtain ⟨hreg, rs, r, hrs, hgen, -, hr, hst⟩ :=
    DCAG.Divisors.exists_isSystemOfParameters_stalk_eq_of_isStrictNormalCrossingsDivisor _ h y
      (by rwa [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal])
  have hp : IsRegularSystemOfParametersList rs := ⟨hgen, hrs.2⟩
  let P (t : {t : T // t.1 ⤳ y}) : Ideal (Y.presheaf.stalk y) :=
    IdealSheafData.stalk (vanishingIdeal ⟨closure {t.1.1}, isClosed_closure⟩) y
  have hP (t) : (P t).IsPrime := isPrime_stalk_vanishingIdeal_closure t.2
  have hinf : ⨅ t, P t = Ideal.span {(rs.take r).prod} :=
    (stalk_vanishingIdeal_eq_iInf hfin hZ y).symm.trans hst
  have key (t) : ∃ i : Fin rs.length, P t = Ideal.span {rs.get i} := by
    have h1 : (rs.take r).prod ∈ P t :=
      iInf_le P t (hinf ▸ Ideal.mem_span_singleton_self _)
    obtain ⟨x, hx, hxt⟩ := ((hP t).multiset_prod_mem_iff_exists_mem (rs.take r)).1
      (by rwa [Multiset.prod_coe])
    obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_of_mem_take hx)
    have h2 : (Ideal.span {rs.get i}).IsPrime :=
      (Ideal.span_singleton_prime (hp.prime_get i).ne_zero).2 (hp.prime_get i)
    have h3 : ⨅ t, P t ≤ Ideal.span {rs.get i} := by
      rw [hinf, Ideal.span_singleton_le_span_singleton]
      exact List.dvd_prod hx
    rw [← Finset.inf_univ_eq_iInf] at h3
    obtain ⟨t', -, ht'⟩ := (Ideal.IsPrime.inf_le' h2).1 h3
    have h4 : Ideal.span {rs.get i} ≤ P t := (Ideal.span_singleton_le_iff_mem _).2 hxt
    have h5 := eq_of_specializes_of_coheight_le_one
      (specializes_of_stalk_vanishingIdeal_closure_le t'.2 t.2 (ht'.trans h4))
      (hT _ t'.1.2).ge (hT _ t.1.2).le
    obtain rfl : t' = t := Subtype.ext (Subtype.ext h5)
    exact ⟨i, le_antisymm ht' h4⟩
  choose e he using key
  refine ⟨rs, ⟨e, fun t t' hte ↦ ?_⟩, hp, he⟩
  have h1 : P t = P t' := by rw [he, he, hte]
  exact Subtype.ext (Subtype.ext (eq_of_specializes_of_coheight_le_one
    (specializes_of_stalk_vanishingIdeal_closure_le t.2 t'.2 h1.le) (hT _ t.1.2).ge
      (hT _ t'.1.2).le))

/-- The ideal of `Z` at a point `y` is generated by the product of the local equations of the
components through `y`. -/
private theorem stalk_eq_span_prod (hfin : T.Finite) (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t})
    {y : Y} [IsRegularLocalRing (Y.presheaf.stalk y)] {rs : List (Y.presheaf.stalk y)}
    (hp : IsRegularSystemOfParametersList rs) [Fintype {t : T // t.1 ⤳ y}]
    (e : {t : T // t.1 ⤳ y} ↪ Fin rs.length)
    (he : ∀ t : {t : T // t.1 ⤳ y},
      IdealSheafData.stalk (vanishingIdeal ⟨closure {t.1.1}, isClosed_closure⟩) y =
        Ideal.span {rs.get (e t)}) :
    IdealSheafData.stalk (vanishingIdeal Z) y = Ideal.span {∏ t, rs.get (e t)} := by
  rw [stalk_vanishingIdeal_eq_iInf hfin hZ, ← hp.iInf_span_singleton_get e]
  exact iInf_congr he

/-- **Remark 9.5 (2)** (`rem:vanishing-divisors`), the local equations of a strict normal crossings
divisor.

Source statement: "Let $Y$ be a regular Noetherian scheme.  A reduced divisor $D$ on $Y$ is a strict
normal crossings divisor if, and only if, it satisfies the following condition.  For every
$y \in Y$, the components of $D$ through $y$ have local equations at $y$ which form part of a
regular system of parameters of $\mathcal{O}_{Y,y}$."

The components of `D` are the closures of the points of a set `T` of points of codimension one, and
`Z` is the support of `D`.  The regular system of parameters is the list `rs`, and `e` chooses in it
a local equation for every component through `y`.  For a `ℚ`-divisor `D` take the support of the
coefficients for `T`, by `AlgebraicGeometry.AlgebraicCycle.coe_closedSupport`. -/
@[paper Lan26m "rem:vanishing-divisors" "(2, local equations)"]
theorem hasStrictNormalCrossingsSupport_iff (hY : IsRegular Y) (hT : ∀ t ∈ T, coheight t = 1)
    (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) :
    HasStrictNormalCrossingsSupport Z ↔ ∀ y : Y, ∃ (rs : List (Y.presheaf.stalk y))
      (e : {t : T // t.1 ⤳ y} ↪ Fin rs.length), IsRegularSystemOfParametersList rs ∧
        ∀ t : {t : T // t.1 ⤳ y},
          IdealSheafData.stalk (vanishingIdeal ⟨closure {t.1.1}, isClosed_closure⟩) y =
            Ideal.span {rs.get (e t)} := by
  have hfin := finite_of_coe_eq_biUnion_closure hT hZ
  have := hfin.to_subtype
  have hreg := ((isRegular_tfae Y).out 1 2 rfl rfl).1 hY |>.2
  refine ⟨fun h y ↦ ?_, fun h ↦ ⟨?_, fun z ↦ ?_⟩⟩
  · by_cases hy : y ∈ Z
    · exact exists_embedding_of_hasStrictNormalCrossingsSupport hT hfin hZ h hy
    · have := hreg y
      obtain ⟨rs, hrs⟩ := isRegularLocalRing_iff_hasRegularSystemOfParameters.1 (hreg y)
      have : IsEmpty {t : T // t.1 ⤳ y} := ⟨fun t ↦ hy (by
        rw [← SetLike.mem_coe, hZ]
        exact Set.mem_biUnion t.1.2 (specializes_iff_mem_closure.1 t.2))⟩
      exact ⟨rs, Function.Embedding.ofIsEmpty, hrs, isEmptyElim⟩
  · classical
    refine DCAG.Divisors.isEffectiveCartierDivisor_of_forall_stalk _ fun y _ ↦ ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hy, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    have := hreg y
    have := IsRegularLocalRing.isDomain (Y.presheaf.stalk y)
    have := Fintype.ofFinite {t : T // t.1 ⤳ y}
    obtain ⟨rs, e, hp, he⟩ := h y
    exact ⟨⟨U, hU⟩, hy, ∏ t, rs.get (e t), mem_nonZeroDivisors_of_ne_zero
      (Finset.prod_ne_zero_iff.2 fun t _ ↦ (hp.prime_get _).ne_zero),
      (IdealSheafData.stalk_eq_map_germ _ y ⟨U, hU⟩ hy).symm.trans
        (stalk_eq_span_prod hfin hZ hp e he)⟩
  · have hz₀ := hreg ((vanishingIdeal Z).subschemeι z)
    have := Fintype.ofFinite {t : T // t.1 ⤳ (vanishingIdeal Z).subschemeι z}
    obtain ⟨rs, e, hp, he⟩ := h ((vanishingIdeal Z).subschemeι z)
    obtain ⟨ys, hys, hle, hprod⟩ := hp.exists_perm_prod_take_eq e
    have hz : (vanishingIdeal Z).subschemeι z ∈ (Z : Set Y) := by
      rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal Z,
        ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨z, rfl⟩
    obtain ⟨t, ht, htz⟩ := Set.mem_iUnion₂.1 (hZ ▸ hz)
    refine ⟨hz₀, ys, _, ⟨?_, hys.2⟩, hys.1, Fintype.card_pos_iff.2
      ⟨⟨⟨t, ht⟩, specializes_iff_mem_closure.2 htz⟩⟩, hle, ?_⟩
    · rw [hys.1]
      exact (maximalIdeal.isMaximal _).isPrime.radical
    · rw [IdealSheafData.ker_stalkMap_subschemeι_eq_stalk, stalk_eq_span_prod hfin hZ hp e he,
        hprod]

/-- **Remark 9.5 (2)** (`rem:vanishing-divisors`), smaller divisors.

Source statement: "In particular, a reduced divisor whose support is contained in a strict normal
crossings divisor is a strict normal crossings divisor."

The divisors are given by the sets `T` and `T'` of the generic points of their components, as in
`AlgebraicGeometry.hasStrictNormalCrossingsSupport_iff`. -/
@[paper Lan26m "rem:vanishing-divisors" "(2, smaller divisors)"]
theorem HasStrictNormalCrossingsSupport.mono (hY : IsRegular Y) (hT : ∀ t ∈ T, coheight t = 1)
    (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) {T' : Set Y} (hT' : ∀ t ∈ T', coheight t = 1)
    {Z' : Closeds Y} (hZ' : (Z' : Set Y) = ⋃ t ∈ T', closure {t}) (hle : Z' ≤ Z)
    (h : HasStrictNormalCrossingsSupport Z) : HasStrictNormalCrossingsSupport Z' := by
  have hsub : T' ⊆ T := fun t ht ↦ by
    have htZ : t ∈ (Z : Set Y) := hle (by
      rw [← SetLike.mem_coe, hZ']
      exact Set.mem_biUnion ht (subset_closure rfl))
    obtain ⟨t', ht', hs⟩ := Set.mem_iUnion₂.1 (hZ ▸ htZ)
    exact eq_of_specializes_of_coheight_le_one (specializes_iff_mem_closure.2 hs) (hT _ ht').ge
      (hT' _ ht).le ▸ ht'
  refine (hasStrictNormalCrossingsSupport_iff hY hT' hZ').2 fun y ↦ ?_
  obtain ⟨rs, e, hp, he⟩ := (hasStrictNormalCrossingsSupport_iff hY hT hZ).1 h y
  exact ⟨rs, ⟨fun t ↦ e ⟨⟨t.1.1, hsub t.1.2⟩, t.2⟩, fun t t' htt ↦ Subtype.ext (Subtype.ext
    (congrArg (fun s ↦ s.1.1) (e.injective htt)))⟩, hp, fun t ↦ he ⟨⟨t.1.1, hsub t.1.2⟩, t.2⟩⟩

end AlgebraicGeometry
