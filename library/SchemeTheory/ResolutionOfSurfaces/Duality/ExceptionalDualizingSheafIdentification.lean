/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ExceptionalDualizingSheafIdentification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategoryModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionRightAdjointSheafHomLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportQuasicoherentAnyModel
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleDualEvaluation
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.EffectiveCartierAdjunctionModule
public import SchemeTheory.Divisors.ReesRestrictDegOne
public import SchemeTheory.Divisors.ReesSheafData
public import SchemeTheory.Divisors.TwistOneIdealSheaf
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Comparison
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Basic
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.CodimOneSubscheme.ProjHeightOne
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.DegreeOneCover
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.Divisors.RelativeProjSituation.QuasiCompact
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Absolute
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Local
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwist
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistTransition
public import SchemeTheory.Divisors.BlowUpChartCover.Cartier
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeGluing
public import SchemeTheory.ConstructionsOfSchemes.ProjTrivialization.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.Descent
public import SchemeTheory.DeRhamCohomology.ProjEulerSequence.StructureMorphism
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.AffineOpenHom
public import SchemeTheory.Divisors.ReesAlgebra.AffineCharts
public import SchemeTheory.Divisors.ReesComparison
public import SchemeTheory.CohomologyOfSchemes.IdealPowerCohomologySequence
public import SchemeTheory.Divisors.EffectiveCartier.SumSequence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import Preliminaries.SheavesOfModules.Coherent
public import SchemeTheory.Varieties.ProjectiveSpace.HyperplaneTwistSequence
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.KrullDimension.Module
public import SchemeTheory.Divisors.ExceptionalCartier
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Surjective
public import SchemeTheory.Divisors.ExceptionalChart
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MorphismsOfSchemes.Differentials.BaseChange
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import SchemeTheory.Divisors.IsomorphismOffCenter.Basic
public import SchemeTheory.Divisors.Transform.Integral
public import SchemeTheory.Divisors.TwoGeneratorQuotient
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Embedded
public import SchemeTheory.Divisors.AssociatedPoints.EmbeddedCharacterization
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.Serre
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Divisors.EffectiveCartier.DimensionDrop
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Data.ENat.Monoid
public import Mathlib.RingTheory.KrullDimension.Regular
public import SchemeTheory.Descent.LocalProperties.SerreCondition
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.MorphismsOfSchemes.FiniteType.LocallyNoetherian
public import SchemeTheory.PropertiesOfSchemes.Normal
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.CommutativeAlgebra.Depth.AlgebraMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import Preliminaries.ModulesOnSites.Sheaf.FlatIdealTorsionFree
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import Mathlib.SetTheory.Cardinal.ENat
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulay
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import Preliminaries.MoreOnAlgebra.LocalizedEquiv
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Regular.RegularSequence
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
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.GroupTheory.GroupAction.Ring
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Localization.Module
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Preliminaries.Topology.Dimension.Krull
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.TensorProduct.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.InternalHomCoherent.LocalKernel
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.Varieties.FiberRank.GenericPoint
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import Preliminaries.Topology.Sober.Generization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.Divisors.DivisorPicardClass
public import SchemeTheory.Divisors.EffectiveCartier
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.ModulesOnSites.Sheaf.TensorConstructionsAgree
public import Preliminaries.ModulesOnSites.Sheaf.TensorAssociatorSections
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import SchemeTheory.Schemes.QcohLimits.Basic
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import SchemeTheory.CohomologyOfSchemes.AmpleCohomologicalCriterion.Sections
public import SchemeTheory.Divisors.DivisorSum.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.SteinFactorization.NormalBase
public import SchemeTheory.MorphismsOfSchemes.Birational.IsoOverDenseOpen
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.CommutativeAlgebra.Nagata.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import SchemeTheory.LimitsOfSchemes.AffineBaseCohomology
public import SchemeTheory.LimitsOfSchemes.BaseChangeVanishing
public import SchemeTheory.MoreOnFlatness.Blowup.DominatedByBlowup
public import SchemeTheory.LocalCohomology.LocalCohomology.CoherentPushforwardCriterion
public import SchemeTheory.MorphismsOfSchemes.Birational.Stability
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.GenericFibre
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormulaGeneral
public import SchemeTheory.MorphismsOfSchemes.MoreMorphisms.FiniteOverSmoothInputs.FibreDimensionFormula
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.Height
public import Preliminaries.Topology.Irreducible.GenericPoints
public import SchemeTheory.MorphismsOfSchemes.Birational.Dominant
public import SchemeTheory.MorphismsOfSchemes.DimensionFormula.FunctionField
public import SchemeTheory.MorphismsOfSchemes.Normalization.BirationalIsIso
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.CohomologyOfSchemes.GlobalGeneration.ZeroDimensionalSupport
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.Varieties.NormalizationBaseChangeBirational.Basic
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.Topology.Noetherian.QuasiCompactLocally
public import SchemeTheory.LimitsOfSchemes.ContractingRationalCurves
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.CohomologyPresheafComparison
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.SitesAndSheaves.GlobalSections.CohomologyAtTheTerminalObject
public import SchemeTheory.Schemes.Immersion.ClosedSubspaceScheme
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Exact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.TensorExact
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.Ideal.Span
public import Preliminaries.SheavesOfModules.Generators.TensorGloballyGenerated
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingSheafDuality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTilde.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverFieldDuality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DerivedQCoh.AffineOpensChaoticQuasicoherentEquality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizingModule
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.AffineRightAdjointDerivedHom
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.Cotangent
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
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
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Abel
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.AdicCompletion.OfTensorProductBijective
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.CommutativeAlgebra.Depth.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.FaithfullyFlatDescent
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Preliminaries.CommutativeAlgebra.Serre.FlatAscent
public import Preliminaries.CommutativeAlgebra.Depth.RingEquiv
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ExtDegreeBounds
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomFinite
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDualityRing.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDualityRing.Ext
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.Composition
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.MoreOnMorphisms.FibreDimension.IntegralReduction
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.RestrictOpen
public import SchemeTheory.CohomologyOfSchemes.FormalFunctionsFrom02O8
public import SchemeTheory.CohomologyOfSchemes.StalkFormalFunctionsFrom02O8
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomVariance
public import Preliminaries.SheavesOfModules.ProperMapping.CoherenceClosure
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.AffineSections
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.Adjunction
public import SchemeTheory.CohomologyOfSchemes.InternalHomCoherent.AffineSections
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.Algebra.Module.Presentation.Finite
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotPow
public import Mathlib.CategoryTheory.CofilteredSystem
public import Preliminaries.Categories.MittagLefflerSections
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.MorphismsOfSchemes.LeibnizDerivation.Affine
public import SchemeTheory.CohomologyOfSchemes.FormalGeometry.CoherentAdicSystem.Equivalence
public import SchemeTheory.LocalCohomology.UniformCohomologyBound
public import SchemeTheory.LimitsOfSchemes.CohomologyLinear
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.GlobalSheafCohomology
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.Coherent
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFullyFaithful.SectionsComplete
public import Preliminaries.SheavesOfModules.StalkExactness
public import SchemeTheory.LocalCohomology.LowDegree
public import Mathlib.Order.KrullDimension
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import SchemeTheory.MorphismsOfSchemes.Support.FibreStalkBridges
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.VanishingTransfer
public import Preliminaries.CohomologyOfSheaves.Vanishing.SpectralSpaces
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import SchemeTheory.LimitsOfSchemes.SituationProjective
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.StructureSheafCoherent
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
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
public import SchemeTheory.Divisors.IdealSheafPullbackComap
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineGeneration
public import SchemeTheory.Divisors.Transform.GenericPoints
public import SchemeTheory.Divisors.IsoOffCentre
public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.FibrePoints
public import Preliminaries.CommutativeAlgebra.Blowup.RegularSurfaceBlowup
public import SchemeTheory.Divisors.Transform.Birational
public import SchemeTheory.Divisors.Transform.StandardChart
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.FiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.MonogenicN1
public import Preliminaries.CommutativeAlgebra.Nagata.Shrink
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import SchemeTheory.MorphismsOfSchemes.NormalizationBirational.Basic
public import SchemeTheory.PropertiesOfSchemes.Regular
public import Preliminaries.CommutativeAlgebra.Blowup.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.Tactic.Polynomial.Basic
public import SchemeTheory.Divisors.EffectiveCartierCriterion
public import SchemeTheory.CohomologyOfSchemes.AffineBase
public import Mathlib.Topology.KrullDimension
public import SchemeTheory.Divisors.IdealSheafSequence.Basic
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.LongExactSequence
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Sites.Spaces
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorDegreeZero
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.DerivedBounds
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Exactness
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SingleQuasiCoherent
public import Preliminaries.CohomologyOfSheaves.Homology.StrictlyPerfectRestriction
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.Coherent
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.LimitsOfSchemes.LimitDescentGlueing.Glueing
public import SchemeTheory.LimitsOfSchemes.AffineNoetherianApproximation
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.ModuleSupport
public import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.Basic
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Order.SuccPred.ENat
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import SchemeTheory.LimitsOfSchemes.ProperFinitePresentationLimit
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportClosedSubset.AugmentationInvertedByDerivedFunctor
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness

/-!
# `ω_E = H¹(a(ω_X))` is the dualizing sheaf of the exceptional curve over `κ`

In Situation [Stacks, Tag 0B4W] let `X` be the blowup of `Spec(A)` in the maximal ideal,
`i : E ⟶ X` its exceptional divisor and `g : E ⟶ Spec(κ)` the structure morphism of `E` over the
centre. Let `ω_A` be a dualizing module for `A` and let `ω_X` be a dualizing module on `X`
normalized in the sense of [Stacks, Remark 0B4R]. This file proves

`AlgebraicGeometry.BlowUpDualizing.exceptionalDualizingModule A ω_X ≅`
`DCAG.Duality.dualizingSheafOverField g`,

so that the module clause (1) of [Stacks, Tag 0B64]
(`AlgebraicGeometry.BlowUpDualizing.nonempty_exceptionalDualizingModule_iso_curveTwist`)
identifies with `ω_X|_E ⊗ 𝒪_E(-1)` is *the* dualizing sheaf of `E` as a proper curve over `κ`.
The corollary
`AlgebraicGeometry.BlowUpDualizing.nonempty_pullback_iso_dualizingSheafOverField_twist` is the
form the source uses in the proofs of clauses (2) and (3) of that tag: `ω_X|_E ≅ ω_E ⊗ 𝒪_E(1)`.

## Main results

* `AlgebraicGeometry.BlowUpDualizing`
  `.nonempty_exceptionalDualizingModule_iso_dualizingSheafOverField` — the identification.

## The proof

`AlgebraicGeometry.RationalSingularitySituation`
`.nonempty_homologyOne_twistedInverseImage_iso_dualizingSheaf_of_dualizingNormalization`
propagates the normalization of [Stacks, Remark 0B4R] along the square `g ≫ j = i ≫ f` and reads
it on cohomology; its `i^!` is the right adjoint of [Stacks, Tag 0A9E] at the locally small
derived category of [Stacks, Tag 079Q]. `exceptionalDualizingModule` is instead `H¹` of derived
sheaf Hom with exact support at `CategoryTheory.HasDerivedCategory.standard`. The two are joined
by [Stacks, Tag 0A9X] at the locally small model,
`DCAG.Duality.LocallySmall.isDerivedSheafHomRightAdjoint_of_pseudoCoherent`, fed with the
adjunction of [Stacks, Tag 0A9E], and by a crossing of models for `R𝓗om(𝒪_E, -)`, for `H¹` and for
placement in degree zero (`DCAG.Duality.AnyModel.derivedSheafHomExactSupportModelIso`,
`DCAG.DerivedModel.modelHomologyFunctorIso`,
`DCAG.DerivedModel.modelSingleFunctorIso`).

## Provenance

The model comparisons `DCAG.DerivedModel.modelCompQhIso`,
`DCAG.DerivedModel.modelSingleFunctorIso` and the identification itself are used as they
stand; the comparison for `R𝓗om(𝒪_E, -)` is stated here for the arbitrary-model
functor `DCAG.Duality.AnyModel.derivedSheafHomExactSupport` of this tree.

## References

* [Stacks Project, Tag 0B64](https://stacks.math.columbia.edu/tag/0B64)
* [Stacks Project, Tag 0B4W](https://stacks.math.columbia.edu/tag/0B4W)
* [Stacks Project, Tag 0B4R](https://stacks.math.columbia.edu/tag/0B4R)
* [Stacks Project, Tag 0A9X](https://stacks.math.columbia.edu/tag/0A9X)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 079Q](https://stacks.math.columbia.edu/tag/079Q)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction
open DCAG.Perfect (derivedEquivalence)
open DCAG.Duality (singleQuasiCoherent)
open DCAG.DerivedModel (modelHomologyFunctorIso rightDerivedModelIso)

universe w z u v

namespace DCAG.DerivedModel

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- **The comparison equivalence identifies the two localizations of the homotopy category.** It
is the comparison of the two localizations `Qh` themselves, so this is
`CategoryTheory.Localization.compUniqFunctor`. -/
def modelCompQhIso (h₁ : HasDerivedCategory.{w} A) (h₂ : HasDerivedCategory.{z} A) :
    @DerivedCategory.Qh A _ _ h₁ ⋙ (derivedEquivalence h₁ h₂).functor ≅
      @DerivedCategory.Qh A _ _ h₂ :=
  Localization.compUniqFunctor _ _ _

/-- **The comparison equivalence identifies the two single-object functors.** An object of `A`
placed in degree `n`, read in one model and carried over by the comparison, is the same object
placed in degree `n` in the other model. -/
def modelSingleFunctorIso (h₁ : HasDerivedCategory.{w} A) (h₂ : HasDerivedCategory.{z} A)
    (n : ℤ) :
    @DerivedCategory.singleFunctor A _ _ h₁ n ⋙ (derivedEquivalence h₁ h₂).functor ≅
      @DerivedCategory.singleFunctor A _ _ h₂ n :=
  Functor.associator (CochainComplex.singleFunctor A n) (@DerivedCategory.Q A _ _ h₁)
      (derivedEquivalence h₁ h₂).functor ≪≫
    Functor.isoWhiskerLeft (CochainComplex.singleFunctor A n) (modelCompQIso h₁ h₂)

end DCAG.DerivedModel

namespace DCAG.Duality.AnyModel

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- **`R ℰom(𝒪_Z, -)` read at two models of the derived category.** The right derived functor of
sheaf Hom with exact support along a closed quotient morphism of ringed spaces, taken at one
choice of derived categories and at another, agree up to the comparison equivalences on source
and target: both are total right derived functors of the same functor out of the homotopy
category, and a total right derived functor is unique up to a canonical isomorphism. -/
def derivedSheafHomExactSupportModelIso
    (hX₁ : HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing S.X)))
    (hZ₁ : HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing S.Z)))
    (hX₂ : HasDerivedCategory.{z} (SheafOfModules.{u} (structureSheafRing S.X)))
    (hZ₂ : HasDerivedCategory.{z} (SheafOfModules.{u} (structureSheafRing S.Z))) :
    @derivedSheafHomExactSupport S hX₁ hZ₁ ⋙ (derivedEquivalence hZ₁ hZ₂).functor ≅
      (derivedEquivalence hX₁ hX₂).functor ⋙ @derivedSheafHomExactSupport S hX₂ hZ₂ :=
  rightDerivedModelIso
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing S.X))
      (ComplexShape.up ℤ))
    (@derivedSheafHomExactSupportComparison S hX₁ hZ₁)
    (@derivedSheafHomExactSupportComparison S hX₂ hZ₂)
    (DCAG.DerivedModel.modelCompQhIso hX₁ hX₂)
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DCAG.DerivedModel.modelCompQhIso hZ₁ hZ₂))

end DCAG.Duality.AnyModel

end
