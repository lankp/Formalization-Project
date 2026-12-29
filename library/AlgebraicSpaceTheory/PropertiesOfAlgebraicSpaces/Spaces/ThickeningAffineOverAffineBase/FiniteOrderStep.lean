/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ThickeningAffineOverAffineBase/FiniteOrderStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.IdealSheafInclusion
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyGlue.AffineOpenVanishing
public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Natural
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionTFAE.Basic
public import SchemeTheory.MorphismsOfSchemes.ClosedPushforward.Quasicoherent
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.LongExactSequence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSurjection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtFinitePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointTopologyEtaleOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Yoneda
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Preliminaries.SitesAndSheaves.Density
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.Completion
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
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
public import Preliminaries.MoreOnAlgebra.Algebra.AdicTopology.Continuous
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.UniformRing
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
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
public import Mathlib.RingTheory.Etale.Basic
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
public import Mathlib.CategoryTheory.Sites.PreservesLimits
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.WalkingPair
public import Mathlib.CategoryTheory.Sites.Canonical
public import Preliminaries.SetTheory.Cutoff
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductInclusion
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import Preliminaries.SitesAndSheaves.QuasiCompact
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteCoproduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteCoproductLargeValued
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import Mathlib.CategoryTheory.Sites.Sheafification
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.RingTheory.RingHom.FiniteType
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.List.TFAE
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
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.ShrinkYoneda
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteTypeStackSmall
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SmallSite
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentabilityCriteria
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import Preliminaries.SetTheory.Monomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import Preliminaries.CommutativeAlgebra.AdicCompletion.KerEval
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspaceIdeals
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Thickenings
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Stability
public import Preliminaries.Categories.PullbackCancelMono
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import SchemeTheory.TopologiesOnSchemes.Fppf.Equivalence
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Preliminaries.Categories.Pullback
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcSourceLocalityTransfer
public import Preliminaries.SitesAndSheaves.InfinitaryExtensive
public import AlgebraicSpaceTheory.FormalAlgebraicSpaces.EtaleCover
public import Preliminaries.SitesAndSheaves.QuasiCompact.LocallySurjectiveTransfer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import Mathlib.RingTheory.Ideal.Operations
public import AlgebraicSpaceTheory.FormalAlgebraicSpaces.Affine.QuasiFiniteRepresentableULift
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposMorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcomp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcompCocontinuous
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtalePostcomp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleLocalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SchemeSizeBounds
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteSeparatedRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedMonoCriteria
public import Preliminaries.SetTheory.Coverings
public import Preliminaries.SetTheory.FiniteType
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleAtlasCriterionUnconditional
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.Descent.MorphismProperty.RingHomPi
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoveringSieveDescent
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import Preliminaries.SitesAndSheaves.Pretopology.CombinatorialEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAlgebraic
public import Preliminaries.CommutativeAlgebra.MittagLeffler.InverseSystem
public import Mathlib.CategoryTheory.Limits.VanKampen
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Connected
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Types
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PointsAndCoverings.ChangeOfBaseScheme
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfaeComplete
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import Preliminaries.SetTheory.FlatSurjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SchematicLocusRelativeSizeBound
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPartRepresentable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeLocalCriteria
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Preliminaries.SitesAndSheaves.LocallySurjectiveBaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import Preliminaries.SitesAndSheaves.UliftYonedaCoproduct
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteGluing
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable.FpqcLocal
public import Preliminaries.SetTheory.Topologies.Etale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.FppfCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchematicLocusRelative
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import Preliminaries.SetTheory.OpenCover
public import Preliminaries.SetTheory.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Affine.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import SchemeTheory.Varieties.Defs.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import SchemeTheory.MoreOnFlatness.Etale.LiftAcrossClosedImmersion
public import Mathlib.AlgebraicGeometry.Cover.Directed
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import SchemeTheory.LimitsOfSchemes.CutOut
public import SchemeTheory.LimitsOfSchemes.LimitApproxFunctor.Glue
public import SchemeTheory.Schemes.NoetherianApproximation.GluePair
public import SchemeTheory.MoreOnMorphisms.Thickenings.Affine
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAtlas
public import Mathlib.Algebra.Module.Torsion.Basic
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentExistence
public import SchemeTheory.Schemes.Smooth.TildeTransport
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Etale
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.SmoothMonomorphismOpenImmersion
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.IndQuasiAffineFpqcSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import SchemeTheory.GroupoidSchemes.Spaces.EquivalenceRelations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteLocalSurjectivity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import Preliminaries.Categories.Monoidal.ActionGroupoid
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.RelationsOverSpace
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionSurjectiveOnPointsIso
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.UnramifiedMonomorphism
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation

/-!
# Affineness over a finite-order thickening of an affine base

Let `U` be an algebraic space over an affine object `T` of the site and let `T₀ ⟶ T` be a
finite-order thickening.  If `U ×_T T₀` is affine, then `U` is affine.

The proof is the adic filtration of the defining ideal sheaf `𝓘` of `T₀ ⟶ T`.  The closed
subschemes `Z_j = V(𝓘 ^ (j + 1))` of `T` are objects of the site, affine, and interpolate between
`Z_0 = V(𝓘) ≅ T₀` and `Z_n = V(⊥) ≅ T` when `𝓘 ^ (n + 1) = ⊥`.  Each inclusion `Z_j ⟶ Z_{j+1}`
is a first-order thickening (`DCAG.Thickenings.isFirstOrderThickening_inclusion_pow`), and
`(U ×_T Z_{j+1}) ×_{Z_{j+1}} Z_j ≅ U ×_T Z_j`, so the first-order case
`AlgebraicGeometry.Space.isAffineSpace_of_isFirstOrderThickening_pullback`, applied over the
base `Z_{j+1}`, propagates affineness from `U ×_T Z_j` to `U ×_T Z_{j+1}`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The closed subscheme of the scheme underlying an object `T` of the site cut out by an ideal
sheaf `J`, as an object of the site over `S`. -/
def closedSubschemeOverObj (T : BigFppfOver B S hS)
    (J : ((BigFppfOver.toScheme B S hS).obj T).IdealSheafData) : BigFppfOver B S hS :=
  BigFppfOver.mk B S hS (Scheme.size_lt_of_isClosedImmersion J.subschemeι T.left.property)
    (J.subschemeι ≫ B.inclusion.map T.hom)

/-- The inclusion of the closed subscheme cut out by `J` into `T`, as a morphism of the site. -/
def closedSubschemeOverι (T : BigFppfOver B S hS)
    (J : ((BigFppfOver.toScheme B S hS).obj T).IdealSheafData) :
    closedSubschemeOverObj B S hS T J ⟶ T :=
  Over.homMk (ObjectProperty.homMk J.subschemeι) rfl

/-- The underlying morphism of schemes of `closedSubschemeOverι B S hS T J` is the closed
immersion `J.subschemeι`. -/
lemma toScheme_map_closedSubschemeOverι (T : BigFppfOver B S hS)
    (J : ((BigFppfOver.toScheme B S hS).obj T).IdealSheafData) :
    (BigFppfOver.toScheme B S hS).map (closedSubschemeOverι B S hS T J) = J.subschemeι :=
  rfl

end AlgebraicGeometry.Space
