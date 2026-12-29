/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/InvertibleMapClosedFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
public import Mathlib.CategoryTheory.Sites.PreservesLimits
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.Canonical
public import Preliminaries.SitesAndSheaves.Density
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.WalkingPair
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Yoneda
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Preliminaries.SetTheory.Cutoff
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductInclusion
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import Preliminaries.SitesAndSheaves.QuasiCompact
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Stability
public import Preliminaries.Categories.PullbackCancelMono
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Limits.VanKampen
public import Mathlib.CategoryTheory.Sites.LeftExact
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PointsAndCoverings.ChangeOfBaseScheme
public import Preliminaries.CommutativeAlgebra.MittagLeffler.InverseSystem
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.ShrinkYoneda
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteTypeStackSmall
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SmallSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentabilityCriteria
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSurjection
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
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
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Preliminaries.Categories.Pullback
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoveringSieveSurjective
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.Topology.Algebra.Nonarchimedean.Completion
public import Preliminaries.MoreOnAlgebra.Algebra.AdicTopology.Continuous
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.UniformRing
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.GroupCompletion
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.FiniteType
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicCriterion
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicCompletionComparison
public import Preliminaries.MoreOnAlgebra.TopologicalRings.Completion
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.UniformSpace.CompleteSeparated
public import Mathlib
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.TensorProduct.Basic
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
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Dynamics.Newton
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable.FpqcLocal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.RingTheory.RingHom.FiniteType
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.Topology.Algebra.Nonarchimedean.Bases
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import Mathlib.Topology.Defs.Basic
public import Preliminaries.CommutativeAlgebra.Smooth.Reduced
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import SchemeTheory.Descent.MorphismProperty.FaithfullyFlatRing
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.GroupWithZero.Pi
public import Mathlib.RingTheory.Ideal.Basic
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.SetTheory.Topologies.Etale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import Mathlib.RingTheory.Jacobson.Radical
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Flat.QuotientMap
public import Mathlib.AlgebraicGeometry.Limits
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import SchemeTheory.TopologiesOnSchemes.Fppf.Equivalence
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveStepOne
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomEffectiveDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoveringSieveDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.SeparatedQuasiFiniteEtaleDescent
public import Preliminaries.SitesAndSheaves.QuasiCompact.LocallySurjectiveTransfer
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcSourceLocalityTransfer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspaceIdeals
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Thickenings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvariantSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOfPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedFactorThroughClosedSubspace
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.UniversalFirstOrderThickening
public import Preliminaries.Categories.SubfunctorFactor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import Mathlib.RingTheory.LocalRing.NonLocalRing
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Noetherian.FiniteProduct
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Noetherian.LeadingTerm
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Noetherian.FGMaximalIdeal
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.DiagonalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartSquares
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Unramified.Basic
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import Preliminaries.SetTheory.Monomorphism
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableAtlasTest
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.MorphismsOfSchemes.Differentials.EtaleDescent
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.Syntomic.Morphisms
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Extension.Presentation.Core
public import Preliminaries.CommutativeAlgebra.Syntomic.RelativeGlobalCompleteIntersection
public import Preliminaries.SetTheory.FiniteType
public import SchemeTheory.TopologiesOnSchemes.ExtendingFunctorsSheaf.OpenSubobjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.Bootstrap.Spaces.EtaleSheafSpaceCoverCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import Preliminaries.CommutativeAlgebra.Henselian.Criteria
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.OfHenselization
public import Preliminaries.CommutativeAlgebra.Etale.ResidueFieldExtension
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Types
public import Mathlib.CategoryTheory.Category.Preorder
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Preliminaries.MoreOnAlgebra.DiscreteValuationRing.RamificationIndex
public import Preliminaries.MoreOnAlgebra.Topological
public import Preliminaries.SetTheory.Affine
public import Preliminaries.CommutativeAlgebra.AdicCompletion.KerEval
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.Existence
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Extension.Generators
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotPow
public import Preliminaries.SetTheory.Cardinal.SizeBound
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import Mathlib.Tactic.TFAE
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.IndQuasiAffineFpqcSheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RingHom.Injective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Valuative.Criterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafCondition
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Quot.PicardStackOpenInCoherentStack
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.CoherentSheafCycle
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkInvertible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFiniteTypeQuotient
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePullbackSupportEquality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedInvertibleQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse

/-!
# A map of invertible modules which is an isomorphism on the closed fibre

Let `f : X ⟶ Y` be a universally closed morphism of algebraic spaces and let `Y₀ ⟶ Y` be a
morphism whose image meets every nonempty closed subset of `|Y|`; the model case is the closed
point `Spec κ ⟶ Spec R` of a local ring. Let `X₀ = X ×_Y Y₀` be the fibre. A map `u : M ⟶ N` of
quasi-coherent `𝒪_X`-modules with `N` of finite type is surjective as soon as its restriction to
`X₀` is: the support of `Coker u` is closed, its image in `|Y|` is closed because `f` is closed,
and that image misses the image of `|Y₀|` because formation of the support commutes with
pullback; so the image is empty. If `M` and `N` are invertible, a surjection `M ⟶ N` is an
isomorphism, since on each geometric stalk it is a surjective linear map between free modules
of rank one over the étale local ring.

This is the last step of the proof of Stacks 0DNJ: a section `s : 𝒪_{X_R} ⟶ L` of an invertible
module over a valuation ring `R` whose restriction to the closed fibre is an isomorphism
trivializes `L`.

## Main results

* `AlgebraicGeometry.Space.isIso_of_epi_of_isInvertibleModule`: an epimorphism between
  invertible modules on an algebraic space is an isomorphism.

## Implementation notes

Surjectivity of a map of modules is emptiness of the support of its cokernel
(`AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero`); the cokernel is quasi-coherent
(`AlgebraicGeometry.Space.isQuasicoherentOnSite_cokernel`) and of finite type, so
its support is closed (Stacks 07TZ part (1)) and pulls back to the support of its pullback
(Stacks 07TZ part (3), `AlgebraicGeometry.Space.supportOfSheaf_modulePullback_eq`). The
pullback functor is a left adjoint, so it carries the cokernel of `u` to the cokernel of its
pullback. Points of the fibre product are lifted with Stacks 03H4,
`AlgebraicGeometry.Space.exists_points_of_isPullback`.

## References

* [Stacks Project, Tag 0DNJ](https://stacks.math.columbia.edu/tag/0DNJ)
* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section EpiIso

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

/-- **An epimorphism between invertible modules is an isomorphism.** On every geometric stalk
the map is a surjective linear map between free modules of rank one over the étale local ring,
hence injective (a surjective endomorphism of a finite module is injective); a map of modules
injective on all geometric stalks is a monomorphism, and a monomorphism which is an epimorphism
is an isomorphism. -/
theorem isIso_of_epi_of_isInvertibleModule {Z : AlgebraicSpaces B S hS}
    {M L : Modules.{u, u} B S hS Z.1 Z.2} (hM : IsInvertibleModule Z M)
    (hL : IsInvertibleModule Z L) (φ : M ⟶ L) [Epi φ] : IsIso φ := by
  have hmono : Mono φ := by
    refine (mono_iff_injective_geometricModuleStalkMap B S hS Z φ).mpr fun x => ?_
    obtain ⟨eM⟩ := nonempty_linearEquiv_geometricModuleStalk_of_isInvertibleModule B S hS Z x M hM
    obtain ⟨eL⟩ := nonempty_linearEquiv_geometricModuleStalk_of_isInvertibleModule B S hS Z x L hL
    let ψ : geometricModuleStalk B S hS Z x M →ₗ[etaleLocalRing B S hS Z.1 x]
        geometricModuleStalk B S hS Z x L :=
      { toFun := geometricModuleStalkMap B S hS Z x φ
        map_add' := map_add _
        map_smul' := geometricModuleStalkMap_smul B S hS Z x φ }
    let e := eL.toLinearMap ∘ₗ ψ ∘ₗ eM.symm.toLinearMap
    have hinj : Function.Injective e := OrzechProperty.injective_of_surjective_endomorphism e
      (eL.surjective.comp
        (((epi_iff_surjective_geometricModuleStalkMap B S hS Z φ).mp inferInstance x).comp
          eM.symm.surjective))
    intro a b hab
    apply eM.injective
    apply hinj
    change eL (ψ (eM.symm (eM a))) = eL (ψ (eM.symm (eM b)))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact congrArg eL hab
  exact isIso_of_mono_of_epi φ

end EpiIso

end AlgebraicGeometry.Space

end
