/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/NodeStalkCompleteIntersection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Basic
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.TensorPower.Symmetric
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.AdicCompletion.Noetherian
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
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.CoefficientRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.PowerSeriesRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.RegularSubring
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.RingTheory.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import Preliminaries.CommutativeAlgebra.Support.Basic
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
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
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import SchemeTheory.PropertiesOfSchemes.Normal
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
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.ProductOfLocalRings
public import Preliminaries.CommutativeAlgebra.NoetherNormalization.Basic
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.KrullDimension.Regular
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
public import Preliminaries.CommutativeAlgebra.DimensionFormula.Basic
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
public import Mathlib.RingTheory.LocalProperties.Reduced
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
public import SchemeTheory.MorphismsOfSchemes.Birational.ClosedDenseOpenIso
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import SchemeTheory.Varieties.NormalizationFieldExtension.Basic
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Reduction
public import SchemeTheory.MorphismsOfSchemes.Normalization.GenericPointResidueSpectrum
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange
public import SchemeTheory.Varieties.FindingAffineOpens.OpenImmersionCriterion
public import SchemeTheory.Varieties.GeometricFieldChange.QuasiFiniteCodimensionOne
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Normalization.Relative
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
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
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Topology.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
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
public import Mathlib.AlgebraicGeometry.Noetherian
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
public import Preliminaries.Topology.Dimension.LocalKrullDim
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
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.LocalRing
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic

/-!
# Complete intersection local rings of a scheme over a field

Let `X` be a scheme locally of finite type over a field `k`.  The local ring at a point of `X` is a
complete intersection over `k`, that is, a quotient of a regular local `k`-algebra essentially of
finite type by a regular sequence, if and only if its completion is a quotient of a regular local
ring by a regular sequence.

## Main results

* `AlgebraicGeometry.isCompleteIntersection_stalk_iff_isCompleteIntersectionRing`: the two notions
  agree for the local rings of `X`.

## References

* [Stacks Project, Tag 00SD](https://stacks.math.columbia.edu/tag/00SD)
* [Stacks Project, Tag 09Q3](https://stacks.math.columbia.edu/tag/09Q3)
* [Stacks Project, Tag 09Q6](https://stacks.math.columbia.edu/tag/09Q6)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Let `S` be an algebra of finite type over a field `k` and `L` its localization at a prime.
Then `L` is a complete intersection over `k` if and only if it is a complete intersection ring. -/
private theorem isCompleteIntersection_iff_isCompleteIntersectionRing_of_isLocalization
    (k S L : Type u) [Field k] [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    (q : Ideal S) [q.IsPrime] [CommRing L] [IsLocalRing L] [IsNoetherianRing L] [Algebra k L]
    [Algebra S L] [IsScalarTower k S L] [IsLocalization.AtPrime L q] :
    IsCompleteIntersection k L ↔ LocalCompleteIntersection.IsCompleteIntersectionRing L := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  have : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  let e : L ≃+* Localization.AtPrime q :=
    (IsLocalization.algEquiv q.primeCompl L (Localization.AtPrime q)).toRingEquiv
  have hL := (IsCompleteIntersection.localization_atPrime_tfae.{u, u, u, u} k S q L).out 1 2
  have hq := (IsCompleteIntersection.localization_atPrime_tfae.{u, u, u, u} k S q
    (Localization.AtPrime q)).out 1 2
  refine (hL.trans hq.symm).trans
    ((LocalCompleteIntersection.isCompleteIntersection_atPrime_iff_isCompleteIntersectionRing
      k S q).trans ?_)
  exact ⟨LocalCompleteIntersection.isCompleteIntersectionRing_of_ringEquiv e.symm,
    LocalCompleteIntersection.isCompleteIntersectionRing_of_ringEquiv e⟩

/-- Let `X` be a scheme locally of finite type over a field `k`.  The local ring of `X` at a point
is a complete intersection over `k` if and only if it is a complete intersection ring, that is, its
completion is the quotient of a regular local ring by a regular sequence
([Stacks, Tag 09Q6, part (1)]). -/
theorem isCompleteIntersection_stalk_iff_isCompleteIntersectionRing
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (x : X) :
    letI : Algebra k (X.presheaf.stalk x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
        X.presheaf.germ ⊤ x (by simp)).hom.toAlgebra
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    (IsCompleteIntersection k (X.presheaf.stalk x) ↔
      LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk x)) := by
  let _ : Algebra k (X.presheaf.stalk x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
      X.presheaf.germ ⊤ x (by simp)).hom.toAlgebra
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨-, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let φ : CommRingCat.of k ⟶ Γ(X, U) := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)
  let _ : Algebra k Γ(X, U) := φ.hom.toAlgebra
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have hφ : (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x (by simp) =
      φ ≫ X.presheaf.germ U x hxU :=
    ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
      (congrArg _ (X.presheaf.germ_res (homOfLE le_top) x hxU))))).symm
  have _ : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    .of_algebraMap_eq fun z ↦ congrArg (fun ψ ↦ ψ.hom z) hφ
  have _ : Algebra.FiniteType k Γ(X, U) :=
    (f.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
      (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  have _ : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  exact isCompleteIntersection_iff_isCompleteIntersectionRing_of_isLocalization k Γ(X, U)
    (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal

end AlgebraicGeometry

end
