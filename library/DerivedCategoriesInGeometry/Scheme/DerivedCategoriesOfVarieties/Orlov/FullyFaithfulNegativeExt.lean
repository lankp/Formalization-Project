/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/FullyFaithfulNegativeExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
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

/-!
# A fully faithful exact functor has no negative Ext between images of sheaves

Let `F : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)` be fully faithful and commute with the shift. For perfect
objects `A ∈ D^{≤ 0}` and `B ∈ D^{≥ 0}` — for instance two modules placed in degree zero — every
morphism `F(A)[t] ⟶ F(B)` with `t > 0` vanishes: through the commutation of `F` with the shift
and full faithfulness it is the image of a morphism `A[t] ⟶ B`, and `A[t] ∈ D^{≤ -t}` has no
nonzero morphism to `B ∈ D^{≥ 0}`.

This is the vanishing that makes the Postnikov systems of [Stacks, Section 0G07] unique: the
terms `F(Vᵢ ⊗ 𝒢ᵢ)` of the complex obtained by transforming a resolution of the diagonal are images
of sheaves under the fully faithful `F`, and the source's appeal to "as `F` is fully faithful" is
exactly this statement.

## Main results

* `AlgebraicGeometry.map_shift_hom_eq_zero_of_fullyFaithful`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-- **A fully faithful functor of perfect complexes commuting with the shift has no negative
`Ext` between images of objects in `D^{≤ 0}` and in `D^{≥ 0}`.** -/
theorem map_shift_hom_eq_zero_of_fullyFaithful {X Y : Scheme.{u}}
    (F : PerfectDerivedCategory X ⥤ PerfectDerivedCategory Y) (hF : F.FullyFaithful)
    [F.Additive] [F.CommShift ℤ] (A B : PerfectDerivedCategory X) (hA : A.obj.IsLE 0)
    (hB : B.obj.IsGE 0)
    (t : ℤ) (ht : 0 < t) (u : (F.obj A)⟦t⟧ ⟶ F.obj B) : u = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : A⟦t⟧ ⟶ B, F.map v = (F.commShiftIso t).hom.app A ≫ u :=
    ⟨hF.preimage _, hF.map_preimage _⟩
  have hv0 : v = 0 := by
    apply (ObjectProperty.fullyFaithfulι _).map_injective
    have : (A.obj⟦t⟧).IsLE (-t) :=
      DerivedCategory.TStructure.t.isLE_shift A.obj 0 t (-t) (by omega)
    have : ((ObjectProperty.ι _).obj (A⟦t⟧)).IsLE (-t) :=
      ⟨(DerivedCategory.TStructure.t.isLE_of_iso
        (X := A.obj⟦t⟧) (((ObjectProperty.ι _).commShiftIso t).app A).symm (-t)).le⟩
    rw [Functor.map_zero]
    exact DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ (-t) 0 (by omega) this hB
  have : (F.commShiftIso t).hom.app A ≫ u = 0 := by rw [← hv, hv0, F.map_zero]
  rwa [Preadditive.IsIso.comp_left_eq_zero] at this

end AlgebraicGeometry
