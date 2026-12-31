/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/BoxHomVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.CoherentUniformBound
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.BoxSingle
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Data.Finsupp.Encodable
public import SchemeTheory.LimitsOfSchemes.LimitDescentGlueing.Glueing
public import SchemeTheory.LimitsOfSchemes.AffineNoetherianApproximation
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Smooth
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.LimitsOfSchemes.EventualFiniteness.Basic
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.Topology.Sets.OpenCover
public import SchemeTheory.PropertiesOfSchemes.AmpleTransport.Basic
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
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.LocalDescentRefine
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.ModuleSupport
public import SchemeTheory.LimitsOfSchemes.ChowQcqs.Basic
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import SchemeTheory.LimitsOfSchemes.CofilteredLimits.Basic
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.LimitsOfSchemes.InvertibleUnconditional
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleAffineBase.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.SetTheory.Affine
public import Preliminaries.SetTheory.FiniteType
public import Preliminaries.SetTheory.OpenCover
public import Mathlib.Algebra.Category.CommAlgCat.FiniteType
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ConvolutionPerfect
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernel
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.RegularImmersion
public import SchemeTheory.Divisors.SyntomicIntoSmooth
public import SchemeTheory.MoreOnMorphisms.Perfect.PerfectClosedImmersion
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BaseChangeUnitSingle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PullbackPushforwardDerivedTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalModule
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.GenericFlatness.FlatSingleDerivedPullback
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentThree.TorIndependenceBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.BoundedFlatRepresentative
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Defs
public import SchemeTheory.LimitsOfSchemes.Perfect.Limits
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.HomSystem
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import SchemeTheory.Divisors.Relative.SmoothSection
public import SchemeTheory.LimitsOfSchemes.Descending.ConstructibleImage
public import SchemeTheory.LimitsOfSchemes.FinitePresentationDescent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.IntegralTransformQcoh.Convolution
public import SchemeTheory.ConstructionsOfSchemes.F6Rank89.IdealSheafStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.ZeroDimensionalTestModules
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Preliminaries.CohomologyOfSheaves.BaseChange.TorIndependence.DerivedStalk
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Finiteness.Quotient
public import Mathlib.RingTheory.Ideal.Operations
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleInverseLimitFunctor.MittagLefflerPrefix
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Fractions
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor
public import Mathlib.Tactic
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedBoundedCohomologicalDimension
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.InverseLimit
public import Preliminaries.Categories.EssentiallyConstant.IndObject
public import Preliminaries.Categories.MittagLefflerSections
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.DoubleResolution
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.RingTheory.Filtration
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.RlimBasic
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Preliminaries.DerivedCategories.HomotopyColimit
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MilnorShortExact
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Pi
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedColimits
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.Descent
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.LeftMappingCone
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.RightMappingCone
public import Preliminaries.CohomologyOfSheaves.TensorComplex.ExactFunctor.IsTriangulated
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Preliminaries.MoreOnAlgebra.DerivedComplete.AdicKoszulCompletion.Construction
public import Preliminaries.MoreOnAlgebra.DerivedComplete.AdicKoszulCompletion.LiftReflection
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.MoreOnAlgebra.DerivedComplete.NoetherianKoszulProIso
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.MoreOnAlgebra.DerivedComplete.AdicKoszulPowerDefs
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.MoreOnAlgebra.Tor.Presentation
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.TorShift
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Horseshoe
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.RingTheory.Finiteness.Defs
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.EpiResData
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.BoundedAbove
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.SuccPred.Int
public import Mathlib.Tactic.Ring.Basic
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
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Mathlib.Algebra.Group.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteFreeTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Preliminaries.MoreOnAlgebra.DerivedComplete.CompleteKoszulPowers
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.BifunctorFlip
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.FullSubcategory
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.Localization
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Ring.Shrink
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Preliminaries.Categories.EssentiallyConstant.ProObject
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegreeHom
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncLEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.PCellularComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Filtration
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Defs
public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.MoreOnAlgebra.Functoriality
public import Preliminaries.MoreOnAlgebra.Relations
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.PolynomialRetract
public import Preliminaries.MoreOnAlgebra.TwoTermComplex.BaseChange
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Perfect
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.RegularImmersion
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDiagonalEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ComparisonAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Triangulated
public import Preliminaries.SheavesOfModules.Perfect.ResolutionProperty
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE
public import SchemeTheory.PropertiesOfSchemes.ColimitClose.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.CohomologyOfSheaves.ImmersionIndependence
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.LocalTorAmplitude
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatOpcycles
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Restriction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeColimit
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.LocallyFiniteCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import Mathlib.Algebra.Module.FinitePresentation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LimitHomDescent.ExtensionByZero
public import SchemeTheory.CohomologyOfSchemes.CompactOpenInduction.Basic
public import Preliminaries.DerivedCategories.Perfect.LimitHomDescent.System
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionComplexLevel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentStandardModel
public import SchemeTheory.Schemes.QuasiCoherent.AffineTildeComposition
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalenceStandard
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildePerfect
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.SpecFieldDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreBettiBaseChange
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Preliminaries.CohomologyOfSheaves.TriangleLemmas
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentPerfectColimit
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkCompact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkObject
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBaseChange
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BoundedLocalApproximation
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectPerfectObjectsCanonical
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectProperPushforwardBaseChange
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.CanonicalFunctor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.RelativeEquivalenceIsEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedVarieties.FourierMukai.ProjectionFormulaDischarged
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.KernelCategory
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualCanonicalPairing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.InternalHom.DerivedBoundedBelow
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatHomologyComparison
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RingedSitePerfectnessFromTheSpace

/-!
# No negative `Ext` between derived external products

Let `k` be a field, `X` a proper smooth `k`-scheme and `Y` a `k`-scheme. For finite locally free
`𝒪_X`-modules `ℰ`, `ℰ'` and objects `B`, `B'` of `D(𝒪_Y)` with `B'` quasi-coherent, if
`Hom(B[s], B') = 0` for all `s > 0`, then

`Hom((ℰ ⊠ B)[t], ℰ' ⊠ B') = 0` for all `t > 0`,

where `ℰ ⊠ B = L pr_1^*ℰ ⊗^𝐋 L pr_2^*B` on `X ×_k Y`. This is the vanishing
`Ext^q(ℰᵢ ⊠ F(𝒢ᵢ), ℰⱼ ⊠ F(𝒢ⱼ)) = 0` for `q < 0` of [Stacks, Section 0G07], which makes the
Postnikov systems of the complexes there exist and be unique.

The source reads it off the Künneth formula for `Ext` ([Stacks, Tag 0FXZ]). Here the computation
is done directly: moving the perfect factor `V = L pr_1^*ℰ` across the tensor product with its
dual ([Stacks, Tag 0FPC]), `V^∨ = L pr_1^*(ℰ^∨)`, the adjunction `L pr_2^* ⊣ R pr_{2,*}` and the
integral transform of a derived external product
(`AlgebraicGeometry.isIso_boxTransformMap`) give

`Hom((ℰ ⊠ B)[t], ℰ' ⊠ B') = Hom(B[t], L g^*W ⊗^𝐋 B')`, `W = Rf_*(ℰ^∨ ⊗^𝐋 ℰ')`,

and `W ∈ D(𝒪_{Spec k})` is a finite sum of shifts `𝒪[-p]` with `p ≥ 0`, so the right side is a
retract of a finite sum of groups `Hom(B[t + p], B') = 0`.

## Main results

* `AlgebraicGeometry.subsingleton_hom_of_shiftSums`: `Hom(A, -)` vanishes on
  `smd(add(B[a, b]))` when `Hom(A[p], B)` vanishes for `p ∈ [a, b]`.
* `AlgebraicGeometry.hom_shift_derivedBox_eq_zero`: the vanishing above.

## References

* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
* [Stacks Project, Tag 0FXZ](https://stacks.math.columbia.edu/tag/0FXZ)
* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.DerivedTensor.RingedSite DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Vanishing on a closure of shifts -/

section Closure

variable {C : Type*} [Category C] (A : C)

/-- The objects `Z` with `Hom(A, Z)` a subsingleton. -/
def subsingletonHomProp : ObjectProperty C := fun Z => Subsingleton (A ⟶ Z)

/-- `subsingletonHomProp A` is closed under isomorphisms. -/
instance : (subsingletonHomProp A).IsClosedUnderIsomorphisms where
  of_iso e h := @Equiv.subsingleton _ _ (Iso.homCongr (Iso.refl A) e).symm h

/-- `subsingletonHomProp A` is stable under retracts. -/
instance : (subsingletonHomProp A).IsStableUnderRetracts where
  of_retract h hY := by
    have : Subsingleton (A ⟶ _) := hY
    refine ⟨fun f g => ?_⟩
    calc f = (f ≫ h.i) ≫ h.r := by simp
      _ = (g ≫ h.i) ≫ h.r := by rw [Subsingleton.elim (f ≫ h.i) (g ≫ h.i)]
      _ = g := by simp

/-- `subsingletonHomProp A` is closed under limits of shape `J`. -/
instance (J : Type*) [Category J] : (subsingletonHomProp A).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    have : ∀ j, Subsingleton (A ⟶ h.diag.obj j) := h.prop_diag_obj
    exact ⟨fun f g => h.isLimit.hom_ext fun j => Subsingleton.elim _ _⟩

/-- A hom-set is a subsingleton if the hom-set between isomorphic objects is. -/
private theorem subsingleton_hom_of_iso {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y')
    (h : Subsingleton (X' ⟶ Y')) : Subsingleton (X ⟶ Y) :=
  (Iso.homCongr e e').subsingleton

variable [HasShift C ℤ]

/-- **`Hom(A, -)` vanishes on `smd(add(B[a, b]))` when every `Hom(A[p], B)`, `p ∈ [a, b]`,
vanishes.** -/
theorem subsingleton_hom_of_shiftSums (B : C) (a b : ℤ)
    (h : ∀ p : ℤ, a ≤ p → p ≤ b → Subsingleton (A⟦p⟧ ⟶ B)) {Z : C}
    (hZ : shiftSums B a b Z) : Subsingleton (A ⟶ Z) := by
  refine ((ObjectProperty.retractClosure_le_iff (P := _) (subsingletonHomProp A)).2
    (ObjectProperty.limitsClosure_le ?_)) Z hZ
  refine iSup₂_le fun p hp Z' hZ' => ?_
  obtain ⟨Y, hY, ⟨e⟩⟩ := hZ'
  obtain rfl := (ObjectProperty.singleton_iff _ _).1 hY
  have := h p hp.1 hp.2
  have : Subsingleton (A⟦p⟧ ⟶ Z'⟦p⟧) := subsingleton_hom_of_iso (Iso.refl _) e ‹_›
  exact ⟨fun f g => (shiftFunctor C p).map_injective (Subsingleton.elim _ _)⟩

end Closure

/-! ### The vanishing -/

section Vanishing

attribute [local instance] CategoryTheory.Functor.flip_obj_additive
attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

open DCAG.Cohomology.PerfectComplexes (IsPerfect)

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))

/-- The derived dual of a module placed in degree zero lies in degrees `≥ 0`. -/
theorem isGE_derivedDual_single (E : X.Modules) :
    (DCAG.SheafOfModules.derivedDual X.toRingedSpace.sheaf
      ((DerivedCategory.singleFunctor X.Modules 0).obj E)).IsGE 0 := by
  have h := DCAG.SheafOfModules.isGE_derivedSheafHom X.toRingedSpace.sheaf
    ((DerivedCategory.singleFunctor X.Modules 0).obj E)
    (AlgebraicGeometry.RingedSite.derivedStructureSheaf
      (AlgebraicGeometry.RingedSpace.ringedSite X.toRingedSpace)) 0 0
    (inferInstance : ((DerivedCategory.singleFunctor X.Modules 0).obj E).IsLE 0)
    (inferInstance : ((DerivedCategory.singleFunctor (SheafOfModules
      (DCAG.SheafOfModules.Tensor.ringSheaf
        (AlgebraicGeometry.RingedSpace.ringedSite X.toRingedSpace).O)) 0).obj
        (SheafOfModules.unit _)).IsGE 0)
  rwa [sub_self] at h

/-- A derived tensor product with a flat module in degree zero preserves `D^{≥ 0}`. -/
theorem isGE_dtenR_single_of_isFlat (K : DerivedCategory X.Modules) (hK : K.IsGE 0)
    (N : X.Modules)
    (hN : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.toRingedSpace.sheaf) N) :
    (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj K).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj N)).IsGE 0 := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  let L := DerivedCategory.Q.objPreimage K
  let e : DerivedCategory.Q.obj L ≅ K := DerivedCategory.Q.objObjPreimageIso K
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor X.Modules i).mapIso
    (((derivedTensorProductFunctor X.toRingedSpace.sheaf).mapIso e.symm).app _ ≪≫
      ((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj _).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app N)))
  exact isZero_homology_tensor_single_of_isFlat X.toRingedSpace.sheaf L N hN i
    ((DerivedCategory.isZero_of_isGE K 0 i hi).of_iso
      (((DerivedCategory.homologyFunctorFactors X.Modules i).app L).symm ≪≫
        (DerivedCategory.homologyFunctor X.Modules i).mapIso e))

end Vanishing

end AlgebraicGeometry
