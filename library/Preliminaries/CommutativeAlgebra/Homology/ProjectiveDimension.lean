/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ProjectiveDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Functoriality
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.FieldTheory.JacobsonNoether
public import Mathlib.Algebra.Central.End
public import Mathlib.LinearAlgebra.Basis.MulOpposite
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Central.TensorProduct
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.SimpleRing.Field
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Morita.Matrix
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Central.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.BigOperators
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import Mathlib.Algebra.Azumaya.Basic
public import Mathlib.Algebra.BrauerGroup.Defs
public import Mathlib.Algebra.Central.Matrix
public import Mathlib.LinearAlgebra.Matrix.Unique
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Central.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.CharP.LinearMaps
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.BifunctorAssociator
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.ComplexShapeSigns
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.Tower
public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ImageToKernel
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.EdgeStep
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.PageInfinity
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Mathlib.Algebra.Homology.TotalComplexShift
public import Preliminaries.CommutativeAlgebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Tactic.SuppressCompilation
public import Preliminaries.CommutativeAlgebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.Algebra.Opposites
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Roots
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
public import Mathlib.Algebra.Field.ULift
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Preliminaries.CommutativeAlgebra.Finiteness.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.Module
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Abelian.Images
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Preliminaries.HomologicalAlgebra.Subobject.Limits
public import Mathlib.Order.OrderIsoNat
public import Preliminaries.HomologicalAlgebra.Abelian.Subobject
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Preliminaries.HomologicalAlgebra.Subobject.Basic
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Balanced
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.Antisymmetrization
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.Order.Category.PartOrd
public import Mathlib.CategoryTheory.Limits.EpiMono
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.HomologicalAlgebra.Filtration.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Preliminaries.HomologicalAlgebra.Subobject.Lattice
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Preliminaries.HomologicalAlgebra.Filtration.GradedPieces
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Preliminaries.HomologicalAlgebra.Filtration.Preadditive
public import Preliminaries.HomologicalAlgebra.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Limits.Final.Connected
public import Preliminaries.HomologicalAlgebra.GradedObject
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers
public import Preliminaries.HomologicalAlgebra.Idempotents.Countable
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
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
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import Mathlib.CategoryTheory.Limits.Fubini
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Preliminaries.HomologicalAlgebra.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Fractions
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Preliminaries.Categories.Pullback
public import Mathlib.CategoryTheory.Simple
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Generator.Sheaf
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.CategoryTheory.Sites.Plus
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Subobject.MonoOver
public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Preliminaries.CommutativeAlgebra.TensorProduct
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Analysis.Complex.IsIntegral
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.NumberTheory.Niven
public import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
public import Preliminaries.Fields.PurelyTranscendental
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Preliminaries.Fields.AlgebraicClosure
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Preliminaries.Fields.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Preliminaries.Fields.MvRatFunc.Algebra
public import Preliminaries.Fields.MvRatFunc.Basic
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.FieldTheory.MvRatFunc.Rank
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.MonoidLocalization.Away
public import Mathlib.GroupTheory.MonoidLocalization.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.Ideal
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.Order.JordanHolder
public import Preliminaries.CommutativeAlgebra.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Flat.Basic
public import Preliminaries.Fields.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.CommutativeAlgebra.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Preliminaries.CommutativeAlgebra.Jacobson.Ideal
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Preliminaries.CommutativeAlgebra.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Defs
public import Preliminaries.CommutativeAlgebra.Localization.Ideal
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Preliminaries.CommutativeAlgebra.Nakayama
public import Mathlib.RingTheory.OrzechProperty
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.RingTheory.SimpleRing.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.Support
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Module.Presentation.Finite
public import Mathlib.Algebra.Module.Presentation.Tensor
public import Mathlib.Basic.Finite.Sum
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.ZFC.VonNeumann
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Topology.Bases
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Constructible
public import Preliminaries.Topology.Compact.LocallyQuasiCompact
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Topology.ExtremallyDisconnected
public import Mathlib.Topology.Category.TopCat.Limits.Konig
public import Mathlib.Topology.Order
public import Mathlib.Topology.Maps.Strict.Basic
public import Mathlib.Topology.LocallyClosed
public import Preliminaries.Topology.Noetherian.Retrocompact
public import Mathlib.Topology.GDelta.Basic
public import Preliminaries.Topology.NowhereDense.Local
public import Preliminaries.Topology.NowhereDense.OpenMap
public import Mathlib.Topology.Separation.DisjointCover
public import Mathlib.Topology.Category.Profinite.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.SeparatedMap
public import Mathlib.Topology.Sober
public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.LocallyFinite
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.LocalProperties.Projective
public import Preliminaries.CommutativeAlgebra.Homology.Resolution.Defs.Comparison
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Tactic.ENatToNat

/-!
# Projective dimension

## Main results

* `CategoryTheory.hasProjectiveDimensionLE_tfae_leftResolution`: projective dimension at most `d` in
  terms of resolutions and of syzygies.
* `schanuel`: Schanuel's lemma.

## References

* [Stacks Project, Tag 0CXC](https://stacks.math.columbia.edu/tag/0CXC)
* [Stacks Project, Tag 00O3](https://stacks.math.columbia.edu/tag/00O3)
-/

@[expose] public section

add_to_stacks 065S "(1)" CategoryTheory.ShortComplex.ShortExact.hasProjectiveDimensionLT_X₁
add_to_stacks 065S "(2)" CategoryTheory.ShortComplex.ShortExact.hasProjectiveDimensionLT_X₂
add_to_stacks 065S "(3)" CategoryTheory.ShortComplex.ShortExact.hasProjectiveDimensionLT_X₃

universe v u

section

open CategoryTheory Limits ChainComplex HomologicalComplex

section Helpers

variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ### Resolutions by projectives -/

/-- A projective resolution whose terms lie in a class `Q`, as a left resolution by objects of
`Q`. -/
def leftResolutionOfProjectiveResolution {Q : ObjectProperty C} {X : C}
    (P : ProjectiveResolution X) (hQ : ∀ n, Q (P.complex.X n)) : Q.LeftResolution X where
  complex := P.complex
  property := hQ
  π := P.π

/-- A projective resolution of `X` is a projective resolution of any object isomorphic to `X`,
with the same complex: the augmentation is composed with the isomorphism. -/
private noncomputable def projectiveResolutionOfIso {X Y : C} (e : X ≅ Y)
    (F : ProjectiveResolution X) : ProjectiveResolution Y where
  complex := F.complex
  projective := F.projective
  π := F.π ≫ (single₀ C).map e.hom

private lemma projectiveResolutionOfIso_complex {X Y : C} (e : X ≅ Y)
    (F : ProjectiveResolution X) : (projectiveResolutionOfIso e F).complex = F.complex :=
  rfl

/-- A bound on the projective dimension depends only on the isomorphism class of the object. -/
private lemma hasProjectiveDimensionLT_congr {X Y : C} (e : X ≅ Y) (n : ℕ) :
    HasProjectiveDimensionLT X n ↔ HasProjectiveDimensionLT Y n :=
  ⟨fun _ ↦ hasProjectiveDimensionLT_of_iso e n, fun _ ↦ hasProjectiveDimensionLT_of_iso e.symm n⟩

/-! ### Augmenting and truncating a chain complex -/

/-- The complex obtained by inserting `f : B.X 0 ⟶ Y` in degree `0` is exact in degree `0` exactly
when `f` is an epimorphism. -/
private lemma exactAt_augment_zero (B : ChainComplex C ℕ) {Y : C} (f : B.X 0 ⟶ Y)
    (w : B.d 1 0 ≫ f = 0) : (B.augment f w).ExactAt 0 ↔ Epi f := by
  rw [HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp)]
  exact ShortComplex.exact_iff_epi _ ((B.augment f w).shape 0 0 (by simp))

/-- The complex obtained by inserting `f : B.X 0 ⟶ Y` in degree `0` is exact in degree `1` exactly
when `B.X 1 → B.X 0 → Y` is exact. -/
private lemma exactAt_augment_one (B : ChainComplex C ℕ) {Y : C} (f : B.X 0 ⟶ Y)
    (w : B.d 1 0 ≫ f = 0) :
    (B.augment f w).ExactAt 1 ↔ (ShortComplex.mk (B.d 1 0) f w).Exact := by
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)]
  exact Iff.rfl

/-- Inserting an object in degree `0` shifts exactness in the positive degrees. -/
private lemma exactAt_augment_succ_succ (B : ChainComplex C ℕ) {Y : C} (f : B.X 0 ⟶ Y)
    (w : B.d 1 0 ≫ f = 0) (n : ℕ) :
    (B.augment f w).ExactAt (n + 2) ↔ B.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 3) (n + 2) (n + 1) (by simp) (by simp),
    HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  rfl

/-- Deleting the object in degree `0` shifts exactness in the positive degrees. -/
private lemma exactAt_truncate (A : ChainComplex C ℕ) (n : ℕ) :
    (truncate.obj A).ExactAt (n + 1) ↔ A.ExactAt (n + 2) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    HomologicalComplex.exactAt_iff' _ (n + 3) (n + 2) (n + 1) (by simp) (by simp)]
  rfl

private lemma truncateTo_f_zero (A : ChainComplex C ℕ) : A.truncateTo.f 0 = A.d 1 0 :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- A morphism `φ` from an `ℕ`-indexed chain complex `K` to `Y` placed in degree `0` is a
quasi-isomorphism in degree `0` as soon as `K.X 1 → K.X 0 → Y` is exact and `K.X 0 → Y` is an
epimorphism. -/
private lemma quasiIsoAt_zero_of {K : ChainComplex C ℕ} {Y : C} (φ : K ⟶ (single₀ C).obj Y)
    {g : K.X 0 ⟶ Y} (hg : φ.f 0 = g) (w : K.d 1 0 ≫ g = 0)
    (hex : (ShortComplex.mk (K.d 1 0) g w).Exact) (hepi : Epi g) : QuasiIsoAt φ 0 := by
  subst hg
  rw [ChainComplex.quasiIsoAt₀_iff,
    ShortComplex.quasiIso_iff_of_zeros' _ (K.shape 0 0 (by simp))
      (HomologicalComplex.single_obj_d (ComplexShape.down ℕ) 0 Y 1 0)
      (HomologicalComplex.single_obj_d (ComplexShape.down ℕ) 0 Y 0 0)]
  exact ⟨hex, hepi⟩

/-- Exactness in degree `0` of an `ℕ`-indexed chain complex is epimorphy of `d 1 0`. -/
private lemma epi_d_one_zero (A : ChainComplex C ℕ) (h : A.ExactAt 0) : Epi (A.d 1 0) :=
  (ShortComplex.exact_iff_epi _ (A.shape 0 0 (by simp))).1
    ((HomologicalComplex.exactAt_iff' A 1 0 0 (by simp) (by simp)).1 h)

/-- Let `A` be an acyclic chain complex whose terms in positive degrees are projective. The
truncation of `A` is a projective resolution of `A.X 0`. -/
private noncomputable def ofAcyclic (A : ChainComplex C ℕ)
    (hproj : ∀ n, Projective (A.X (n + 1))) (hex : ∀ n, A.ExactAt n) :
    ProjectiveResolution (A.X 0) where
  complex := truncate.obj A
  projective n := hproj n
  π := A.truncateTo
  quasiIso := ⟨fun n ↦ by
    cases n with
    | zero =>
        exact quasiIsoAt_zero_of _ (truncateTo_f_zero A) (A.d_comp_d 2 1 0)
          ((HomologicalComplex.exactAt_iff' A 2 1 0 (by simp) (by simp)).1 (hex 1))
          (epi_d_one_zero A (hex 0))
    | succ m =>
        rw [quasiIsoAt_iff_exactAt']
        · exact (exactAt_truncate A m).2 (hex (m + 2))
        · apply ChainComplex.exactAt_succ_single_obj⟩

/-! ### Exactness under composing with an epimorphism or a monomorphism -/

/-- Exactness of `X → Y → Z` is unchanged by precomposing with an epimorphism. -/
private lemma exact_of_epi_comp {X' X Y Z : C} {p : X' ⟶ X} [Epi p] {f : X ⟶ Y} {g : Y ⟶ Z}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) (w' : (p ≫ f) ≫ g = 0) :
    (ShortComplex.mk (p ≫ f) g w').Exact := by
  refine (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (S₁ := ShortComplex.mk (p ≫ f) g w') (S₂ := ShortComplex.mk f g w)
    { τ₁ := p, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }).2 h

/-- Exactness of `X → Y → Z` is unchanged by postcomposing with a monomorphism. -/
private lemma exact_of_comp_mono {X Y Z Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {m : Z ⟶ Z'} [Mono m]
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) (w' : f ≫ (g ≫ m) = 0) :
    (ShortComplex.mk f (g ≫ m) w').Exact := by
  refine (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (S₁ := ShortComplex.mk f g w) (S₂ := ShortComplex.mk f (g ≫ m) w')
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := m }).1 h

/-! ### The syzygy sequences of a chain complex -/

/-- The cycles in degree `n + 1` are killed by the map to the cycles in degree `n`. -/
private lemma iCycles_comp_toCycles (A : ChainComplex C ℕ) (n : ℕ) :
    A.iCycles (n + 1) ≫ A.toCycles (n + 1) n = 0 := by
  rw [← cancel_mono (A.iCycles n), Category.assoc, toCycles_i, iCycles_d, zero_comp]

/-- Exactness in degree `n` makes `A.X (n + 1) → A.cycles n` an epimorphism. -/
private lemma epi_toCycles (A : ChainComplex C ℕ) (n : ℕ) (h : A.ExactAt n) :
    Epi (A.toCycles (n + 1) n) :=
  Preadditive.epi_of_isZero_cokernel' _ (A.homologyIsCokernel (i := n + 1) (j := n) (by simp))
    ((A.exactAt_iff_isZero_homology n).1 h)

/-- For a chain complex `A` exact in degree `n`, the sequence
`0 → A.cycles (n + 1) → A.X (n + 1) → A.cycles n → 0` is exact. -/
private lemma shortExact_cycles (A : ChainComplex C ℕ) (n : ℕ) (h : A.ExactAt n) :
    (ShortComplex.mk (A.iCycles (n + 1)) (A.toCycles (n + 1) n)
      (iCycles_comp_toCycles A n)).ShortExact where
  exact := by
    refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
      (fun {W} k hk ↦ A.liftCycles' k n (by simp) ?_) ?_ ?_)
    · rw [← HomologicalComplex.toCycles_i (K := A) (i := n + 1) (j := n), ← Category.assoc, hk,
        zero_comp]
    · intro W k hk
      simp
    · intro W k hk m hm
      rw [← cancel_mono (A.iCycles (n + 1))]
      simpa using hm
  mono_f := inferInstance
  epi_g := epi_toCycles A n h

/-- Let `A` be an acyclic chain complex whose terms in positive degrees are projective. The syzygy
`A.cycles k` has projective dimension at most `d` if and only if `A.cycles (d + k)` is
projective. -/
private lemma hasProjectiveDimensionLT_cycles_iff (A : ChainComplex C ℕ)
    (hproj : ∀ n, Projective (A.X (n + 1))) (hex : ∀ n, A.ExactAt n) (d : ℕ) :
    ∀ k : ℕ, HasProjectiveDimensionLT (A.cycles k) (d + 1) ↔ Projective (A.cycles (d + k)) := by
  induction d with
  | zero =>
      intro k
      simp only [Nat.zero_add]
      exact (projective_iff_hasProjectiveDimensionLT_one (X := A.cycles k)).symm
  | succ d ih =>
      intro k
      rw [show d + 1 + k = d + (k + 1) from by lia]
      exact ((shortExact_cycles A k (hex k)).hasProjectiveDimensionLT_X₃_iff d
        (hproj k)).trans (ih (k + 1))

/-- A syzygy of an acyclic complex of projectives that is followed by a zero term is projective. -/
private lemma projective_cycles_of_isZero_X (A : ChainComplex C ℕ)
    (hproj : ∀ n, Projective (A.X (n + 1))) (hex : ∀ n, A.ExactAt n) (d : ℕ)
    (hz : IsZero (A.X (d + 2))) : Projective (A.cycles d) := by
  have := epi_toCycles A (d + 1) (hex (d + 1))
  have := hproj d
  have hzc : IsZero (A.cycles (d + 1)) :=
    IsZero.of_epi_eq_zero (A.toCycles (d + 2) (d + 1)) (hz.eq_zero_of_src _)
  exact projective_iff_hasProjectiveDimensionLT_one.2
    ((shortExact_cycles A d (hex d)).hasProjectiveDimensionLT_X₃ 0
      hzc.hasProjectiveDimensionLT_zero inferInstance)

/-! ### The augmented complex of a projective resolution -/

/-- The terms of the augmented complex of a projective resolution are projective in the positive
degrees. -/
private lemma projective_augmented_X_succ {X : C} (F : ProjectiveResolution X) (n : ℕ) :
    Projective ((F.complex.toSingle₀AsComplex X F.π).X (n + 1)) :=
  F.projective n

/-- The augmentation `P₀ ⟶ Y` of a projective resolution of `Y`. -/
private noncomputable def πZero {Y : C} (F : ProjectiveResolution Y) : F.complex.X 0 ⟶ Y :=
  ChainComplex.toSingle₀Equiv F.complex Y F.π

private lemma d_comp_πZero {Y : C} (F : ProjectiveResolution Y) :
    F.complex.d 1 0 ≫ πZero F = 0 :=
  (ChainComplex.toSingle₀Equiv F.complex Y F.π).2

private lemma epi_πZero {Y : C} (F : ProjectiveResolution Y) : Epi (πZero F) :=
  inferInstanceAs (Epi (F.π.f 0))

/-- The augmentation of a projective resolution `F` of `Y` is a cokernel of `F.complex.d 1 0`. -/
private lemma exact₀' {Y : C} (F : ProjectiveResolution Y) :
    (ShortComplex.mk (F.complex.d 1 0) (πZero F) (d_comp_πZero F)).Exact :=
  F.exact₀

/-- The augmented complex of a projective resolution is the augmentation of its complex by the
augmentation morphism. -/
private lemma toSingle₀AsComplex_eq {Y : C} (F : ProjectiveResolution Y) :
    F.complex.toSingle₀AsComplex Y F.π = F.complex.augment (πZero F) (d_comp_πZero F) :=
  rfl

/-- The augmented complex of a projective resolution is acyclic. -/
private lemma exactAt_augmented {X : C} (F : ProjectiveResolution X) (n : ℕ) :
    (F.complex.toSingle₀AsComplex X F.π).ExactAt n := by
  rw [toSingle₀AsComplex_eq]
  match n with
  | 0 => exact (exactAt_augment_zero _ _ _).2 (epi_πZero F)
  | 1 => exact (exactAt_augment_one _ _ _).2 (exact₀' F)
  | (n + 2) => exact (exactAt_augment_succ_succ _ _ _ n).2 (F.complex_exactAt_succ n)

/-- The `0`-th syzygy of `X` along a resolution by projectives is `X`. -/
private noncomputable def augmentedCycles₀Iso {X : C} (F : ProjectiveResolution X) :
    (F.complex.toSingle₀AsComplex X F.π).cycles 0 ≅ X :=
  cycles₀Iso (F.complex.toSingle₀AsComplex X F.π)

/-! ### Splicing a resolution onto a short exact sequence -/

section Splice

variable {S : ShortComplex C} (F : ProjectiveResolution S.X₁)

/-- The complex `⋯ → F₁ → F₀ → P → Y → 0` of a short exact sequence `0 → Z → P → Y → 0` and a
projective resolution `F` of `Z`. -/
private noncomputable def spliceComplex : ChainComplex C ℕ :=
  (F.complex.augment (πZero F ≫ S.f) (by rw [← Category.assoc, d_comp_πZero, zero_comp])).augment
    S.g (by change (πZero F ≫ S.f) ≫ S.g = 0; rw [Category.assoc, S.zero, comp_zero])

private lemma projective_spliceComplex_X_succ (hP : Projective S.X₂) :
    ∀ n, Projective ((spliceComplex F).X (n + 1))
  | 0 => hP
  | (n + 1) => F.projective n

/-- The complex `⋯ → F₁ → F₀ → P → Y → 0` is acyclic. -/
private lemma exactAt_spliceComplex (hS : S.ShortExact) (n : ℕ) :
    (spliceComplex F).ExactAt n := by
  have := hS.mono_f
  have := epi_πZero F
  simp only [spliceComplex]
  match n with
  | 0 => exact (exactAt_augment_zero _ _ _).2 hS.epi_g
  | 1 => exact (exactAt_augment_one _ _ _).2 (exact_of_epi_comp (p := πZero F) hS.exact _)
  | 2 =>
      exact (exactAt_augment_succ_succ _ _ _ 0).2
        ((exactAt_augment_one _ _ _).2 (exact_of_comp_mono (exact₀' F) _))
  | (n + 3) =>
      exact (exactAt_augment_succ_succ _ _ _ (n + 1)).2
        ((exactAt_augment_succ_succ _ _ _ n).2 (F.complex_exactAt_succ n))

/-- Let `0 → Z → P → Y → 0` be a short exact sequence with `P` projective. A projective resolution
`F` of `Z` gives the projective resolution `⋯ → F₁ → F₀ → P → Y → 0` of `Y`. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.exists_projectiveResolution_X₃
    (hS : S.ShortExact) (hP : Projective S.X₂) :
    ∃ G : ProjectiveResolution S.X₃, G.complex.X 0 = S.X₂ ∧
      ∀ i, G.complex.X (i + 1) = F.complex.X i :=
  ⟨ofAcyclic (spliceComplex F) (projective_spliceComplex_X_succ F hP) (exactAt_spliceComplex F hS),
    rfl, fun _ ↦ rfl⟩

end Splice

end Helpers

section Main

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The `d`-th syzygy of `X` along a resolution by projectives is projective if and only if `X` has
projective dimension at most `d`. -/
@[ega "0 17.2.1" "more general"]
private lemma projective_cycles_iff (X : C) (F : ProjectiveResolution X) (d : ℕ) :
    Projective ((F.complex.toSingle₀AsComplex X F.π).cycles d) ↔ HasProjectiveDimensionLE X d :=
  (hasProjectiveDimensionLT_cycles_iff (F.complex.toSingle₀AsComplex X F.π)
      (projective_augmented_X_succ F) (exactAt_augmented F) d 0).symm.trans
    (hasProjectiveDimensionLT_congr (augmentedCycles₀Iso F) (d + 1))

/-- If the terms of a resolution of `X` by projectives vanish in degrees `> d`, its `d`-th syzygy is
projective. -/
private lemma projective_cycles_of_isZero (X : C) (F : ProjectiveResolution X) (d : ℕ)
    (h : ∀ i, d < i → IsZero (F.complex.X i)) :
    Projective ((F.complex.toSingle₀AsComplex X F.π).cycles d) :=
  projective_cycles_of_isZero_X _ (projective_augmented_X_succ F) (exactAt_augmented F) d
    (h (d + 1) (by lia))

/-- Let `A` be an acyclic chain complex whose terms in positive degrees are projective. If
`A.cycles (d + k)` is projective, `A.cycles k` has a projective resolution whose terms vanish in
degrees `> d`. -/
private lemma exists_projectiveResolution_of_projective_cycles (A : ChainComplex C ℕ)
    (hproj : ∀ n, Projective (A.X (n + 1))) (hex : ∀ n, A.ExactAt n) (d : ℕ) :
    ∀ k : ℕ, Projective (A.cycles (d + k)) →
      ∃ F : ProjectiveResolution (A.cycles k), ∀ i, d < i → IsZero (F.complex.X i) := by
  induction d with
  | zero =>
      intro k hk
      rw [Nat.zero_add] at hk
      have := hk
      refine ⟨ProjectiveResolution.self _, fun i hi ↦ ?_⟩
      apply HomologicalComplex.isZero_single_obj_X
      lia
  | succ d ih =>
      intro k hk
      obtain ⟨F, hF⟩ := ih (k + 1) (by rwa [show d + (k + 1) = d + 1 + k from by lia])
      have hS := shortExact_cycles A k (hex k)
      obtain ⟨G, -, hG⟩ := hS.exists_projectiveResolution_X₃ F (hproj k)
      refine ⟨G, fun i hi ↦ ?_⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hi
      exact hG (d + 1 + i) ▸ hF _ (by lia)

/-- An object of projective dimension at most `d` which has a projective resolution has one whose
terms vanish in degrees `> d`. -/
@[ega "0 17.2.1" "partial"]
private lemma exists_projectiveResolution_isZero (X : C) [HasProjectiveResolution X] (d : ℕ)
    (h : HasProjectiveDimensionLE X d) :
    ∃ F : ProjectiveResolution X, ∀ i, d < i → IsZero (F.complex.X i) := by
  obtain F₀ := (HasProjectiveResolution.out (Z := X)).some
  obtain ⟨F, hF⟩ := exists_projectiveResolution_of_projective_cycles
    (F₀.complex.toSingle₀AsComplex X F₀.π) (projective_augmented_X_succ F₀)
    (exactAt_augmented F₀) d 0 ((projective_cycles_iff X F₀ d).2 h)
  refine ⟨projectiveResolutionOfIso (augmentedCycles₀Iso F₀) F, fun i hi ↦ ?_⟩
  rw [projectiveResolutionOfIso_complex]
  exact hF i hi

end Main

/-- **Stacks 0CXC.** Let `X` be an object of an abelian category which admits a projective
resolution, and let `d : ℕ`. The following are equivalent: (1) `X` has projective dimension at most
`d`; (2) `X` has a resolution by projectives whose terms vanish in degrees `> d`; (3) for some
resolution of `X` by projectives the `d`-th syzygy, the `d`-th cycles object of the augmented
complex, is projective; (4) for every resolution of `X` by projectives the `d`-th syzygy is
projective. -/
@[stacks 0CXC,
  ega "0 17.2.1" "dim.proj resolution char"]
theorem CategoryTheory.hasProjectiveDimensionLE_tfae_leftResolution {C : Type u}
    [Category.{v} C] [Abelian C] (X : C) [HasProjectiveResolution X] (d : ℕ) :
    List.TFAE
      [HasProjectiveDimensionLE X d,
        ∃ F : ObjectProperty.LeftResolution (isProjective C) X,
          ∀ i, d < i → Limits.IsZero (F.complex.X i),
        ∃ F : ObjectProperty.LeftResolution (isProjective C) X,
          Projective ((F.complex.toSingle₀AsComplex X F.π).cycles d),
        ∀ F : ObjectProperty.LeftResolution (isProjective C) X,
          Projective ((F.complex.toSingle₀AsComplex X F.π).cycles d)] := by
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨F, hF⟩ := exists_projectiveResolution_isZero X d h
    exact ⟨leftResolutionOfProjectiveResolution F F.projective, hF⟩
  tfae_have 2 → 3 := fun ⟨F, hF⟩ ↦
    ⟨F, projective_cycles_of_isZero X (F.toProjectiveResolution F.property) d hF⟩
  tfae_have 3 → 1 := fun ⟨F, hF⟩ ↦
    (projective_cycles_iff X (F.toProjectiveResolution F.property) d).1 hF
  tfae_have 1 → 4 := fun h F ↦
    (projective_cycles_iff X (F.toProjectiveResolution F.property) d).2 h
  tfae_have 4 → 3 := fun h ↦
    let P := (HasProjectiveResolution.out (Z := X)).some
    ⟨leftResolutionOfProjectiveResolution P P.projective, h _⟩
  tfae_finish

end

/-! ### Schanuel's lemma -/

section SchanuelHelpers

variable {R : Type*} [Ring R]
variable {A Q P M : Type*}
  [AddCommGroup A] [AddCommGroup Q] [AddCommGroup P] [AddCommGroup M]
  [Module R A] [Module R Q] [Module R P] [Module R M]

/-- For an exact pair `c, p`, the pair `(c, id) : A × Q → P × Q`, `(p, 0) : P × Q → M` is
exact. -/
private theorem exact_prodMap_id_coprod_zero {c : A →ₗ[R] P} {p : P →ₗ[R] M}
    (hex : Function.Exact c p) :
    Function.Exact (c.prodMap (LinearMap.id : Q →ₗ[R] Q))
      (LinearMap.coprod p (0 : Q →ₗ[R] M)) := by
  rintro ⟨x, y⟩
  simp only [LinearMap.coprod_apply, LinearMap.zero_apply, add_zero, hex x]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(a, y), by simp [ha]⟩
  · rintro ⟨⟨a, q⟩, hq⟩
    exact ⟨a, congrArg Prod.fst hq⟩

/-- For an exact pair `c, p`, the pair `(id, c) : Q × A → Q × P`, `(0, p) : Q × P → M` is
exact. -/
private theorem exact_id_prodMap_zero_coprod {c : A →ₗ[R] P} {p : P →ₗ[R] M}
    (hex : Function.Exact c p) :
    Function.Exact ((LinearMap.id : Q →ₗ[R] Q).prodMap c)
      (LinearMap.coprod (0 : Q →ₗ[R] M) p) := by
  rintro ⟨x, y⟩
  simp only [LinearMap.coprod_apply, LinearMap.zero_apply, zero_add, hex y]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(x, a), by simp [ha]⟩
  · rintro ⟨⟨q, a⟩, hq⟩
    exact ⟨a, congrArg Prod.snd hq⟩

/-- If `0 → A → P → M → 0` is exact, so is `0 → A × Q → P × Q → M → 0`. -/
private theorem schanuel_topRow_exact
    (c : A →ₗ[R] P) (p : P →ₗ[R] M)
    (hc : Function.Injective c) (hp : Function.Surjective p)
    (hex : Function.Exact c p) :
    Function.Injective (c.prodMap (LinearMap.id : Q →ₗ[R] Q)) ∧
    Function.Surjective (LinearMap.coprod p (0 : Q →ₗ[R] M)) ∧
    Function.Exact (c.prodMap (LinearMap.id : Q →ₗ[R] Q))
      (LinearMap.coprod p (0 : Q →ₗ[R] M)) := by
  refine ⟨hc.prodMap Function.injective_id, fun m ↦ ?_, exact_prodMap_id_coprod_zero hex⟩
  obtain ⟨x, rfl⟩ := hp m
  exact ⟨(x, 0), by simp⟩

/-- If `0 → A → P → M → 0` is exact, so is `0 → Q × A → Q × P → M → 0`. -/
private theorem schanuel_botRow_exact
    (c : A →ₗ[R] P) (p : P →ₗ[R] M)
    (hc : Function.Injective c) (hp : Function.Surjective p)
    (hex : Function.Exact c p) :
    Function.Injective ((LinearMap.id : Q →ₗ[R] Q).prodMap c) ∧
    Function.Surjective (LinearMap.coprod (0 : Q →ₗ[R] M) p) ∧
    Function.Exact ((LinearMap.id : Q →ₗ[R] Q).prodMap c)
      (LinearMap.coprod (0 : Q →ₗ[R] M) p) := by
  refine ⟨Function.injective_id.prodMap hc, fun m ↦ ?_, exact_id_prodMap_zero_coprod hex⟩
  obtain ⟨y, rfl⟩ := hp m
  exact ⟨(0, y), by simp⟩

end SchanuelHelpers

section SchanuelPhi

variable {R : Type*} [Ring R]
variable {K L P₁ P₂ M : Type*}
  [AddCommGroup K] [AddCommGroup L] [AddCommGroup P₁] [AddCommGroup P₂] [AddCommGroup M]
  [Module R K] [Module R L] [Module R P₁] [Module R P₂] [Module R M]

/-- Let `0 → K → P₁ → M` and `0 → L → P₂ → M` be exact, and `ψ` an automorphism of `P₁ × P₂` with
`(0, p₂) ∘ ψ = (p₁, 0)`. There is an isomorphism `φ : K × P₂ ≃ P₁ × L` with
`(id, c₂) ∘ φ = ψ ∘ (c₁, id)`. -/
private theorem schanuel_phi_of_psi
    (c₁ : K →ₗ[R] P₁) (c₂ : L →ₗ[R] P₂) (p₁ : P₁ →ₗ[R] M) (p₂ : P₂ →ₗ[R] M)
    (ψ : (P₁ × P₂) ≃ₗ[R] (P₁ × P₂))
    (hc₁ : Function.Injective c₁) (hc₂ : Function.Injective c₂)
    (hex₁ : Function.Exact c₁ p₁) (hex₂ : Function.Exact c₂ p₂)
    (hcomm : (LinearMap.coprod (0 : P₁ →ₗ[R] M) p₂).comp ψ.toLinearMap
        = LinearMap.coprod p₁ (0 : P₂ →ₗ[R] M)) :
    ∃ φ : (K × P₂) ≃ₗ[R] (P₁ × L),
      (LinearMap.id.prodMap c₂).comp φ.toLinearMap
        = ψ.toLinearMap.comp (c₁.prodMap LinearMap.id) := by
  set topLeft : (K × P₂) →ₗ[R] (P₁ × P₂) := c₁.prodMap LinearMap.id
  set botLeft : (P₁ × L) →ₗ[R] (P₁ × P₂) := LinearMap.id.prodMap c₂
  have hTLinj : Function.Injective topLeft := hc₁.prodMap Function.injective_id
  have hBLinj : Function.Injective botLeft := Function.injective_id.prodMap hc₂
  have hMap : Submodule.map ψ.toLinearMap (LinearMap.range topLeft) = LinearMap.range botLeft := by
    rw [← (exact_prodMap_id_coprod_zero hex₁).linearMap_ker_eq,
      ← (exact_id_prodMap_zero_coprod hex₂).linearMap_ker_eq, ← hcomm, LinearMap.ker_comp,
      Submodule.map_comap_eq_of_surjective ψ.surjective]
  let e₂ := LinearEquiv.ofInjective botLeft hBLinj
  refine ⟨LinearEquiv.ofInjective topLeft hTLinj ≪≫ₗ ψ.submoduleMap _ ≪≫ₗ
    LinearEquiv.ofEq _ _ hMap ≪≫ₗ e₂.symm, LinearMap.ext fun z ↦ ?_⟩
  change botLeft (e₂.symm _) = _
  rw [LinearEquiv.ofInjective_symm_apply]
  simp

end SchanuelPhi

/-- **Stacks 00O3**, Schanuel's lemma. Let `0 → K → P₁ → M → 0` and `0 → L → P₂ → M → 0` be exact
with `P₁` and `P₂` projective. There are isomorphisms `φ : K × P₂ ≃ P₁ × L` and
`ψ : P₁ × P₂ ≃ P₁ × P₂` which form, with the identity of `M`, an isomorphism between the exact
sequences `0 → K × P₂ → P₁ × P₂ → M → 0` and `0 → P₁ × L → P₁ × P₂ → M → 0`. -/
@[stacks 00O3]
theorem schanuel
    {R : Type*} [Ring R]
    {K L P₁ P₂ M : Type*}
    [AddCommGroup K] [AddCommGroup L] [AddCommGroup P₁] [AddCommGroup P₂] [AddCommGroup M]
    [Module R K] [Module R L] [Module R P₁] [Module R P₂] [Module R M]
    (c₁ : K →ₗ[R] P₁) (p₁ : P₁ →ₗ[R] M) (c₂ : L →ₗ[R] P₂) (p₂ : P₂ →ₗ[R] M)
    (hP₁ : Module.Projective R P₁) (hP₂ : Module.Projective R P₂)
    -- first short exact sequence `0 → K → P₁ → M → 0`
    (hc₁ : Function.Injective c₁) (hp₁ : Function.Surjective p₁)
    (hex₁ : Function.Exact c₁ p₁)
    -- second short exact sequence `0 → L → P₂ → M → 0`
    (hc₂ : Function.Injective c₂) (hp₂ : Function.Surjective p₂)
    (hex₂ : Function.Exact c₂ p₂) :
    ∃ (φ : (K × P₂) ≃ₗ[R] (P₁ × L)) (ψ : (P₁ × P₂) ≃ₗ[R] (P₁ × P₂)),
      let topLeft : (K × P₂) →ₗ[R] (P₁ × P₂) := c₁.prodMap LinearMap.id
      let topRight : (P₁ × P₂) →ₗ[R] M := LinearMap.coprod p₁ 0
      let botLeft : (P₁ × L) →ₗ[R] (P₁ × P₂) := LinearMap.id.prodMap c₂
      let botRight : (P₁ × P₂) →ₗ[R] M := LinearMap.coprod 0 p₂
      -- (1) both rows are short exact sequences
      (Function.Injective topLeft ∧ Function.Surjective topRight ∧
        Function.Exact topLeft topRight) ∧
      (Function.Injective botLeft ∧ Function.Surjective botRight ∧
        Function.Exact botLeft botRight) ∧
      -- (3a) left square commutes: `(id, c₂) ∘ φ = ψ ∘ (c₁, id)`
      (botLeft.comp φ.toLinearMap = ψ.toLinearMap.comp topLeft) ∧
      -- (3b) right square commutes: `(0, p₂) ∘ ψ = (p₁, 0)`
      (botRight.comp ψ.toLinearMap = topRight) := by
  obtain ⟨s₁, hs₁⟩ := Module.projective_lifting_property p₂ p₁ hp₂
  obtain ⟨s₂, hs₂⟩ := Module.projective_lifting_property p₁ p₂ hp₁
  let ψ : (P₁ × P₂) ≃ₗ[R] (P₁ × P₂) :=
    (LinearEquiv.prodComm R P₁ P₂ ≪≫ₗ (LinearEquiv.refl R P₂).skewProd (.refl R P₁) (-s₂)) ≪≫ₗ
      LinearEquiv.prodComm R P₂ P₁ ≪≫ₗ (LinearEquiv.refl R P₁).skewProd (.refl R P₂) s₁
  have hψ : (LinearMap.coprod (0 : P₁ →ₗ[R] M) p₂).comp ψ.toLinearMap =
      LinearMap.coprod p₁ (0 : P₂ →ₗ[R] M) := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
    have h₁ : ∀ x, p₂ (s₁ x) = p₁ x := LinearMap.congr_fun hs₁
    have h₂ : ∀ y, p₁ (s₂ y) = p₂ y := LinearMap.congr_fun hs₂
    simp [ψ, h₁, h₂]
  obtain ⟨φ, hφ⟩ := schanuel_phi_of_psi c₁ c₂ p₁ p₂ ψ hc₁ hc₂ hex₁ hex₂ hψ
  exact ⟨φ, ψ, schanuel_topRow_exact (Q := P₂) c₁ p₁ hc₁ hp₁ hex₁,
    schanuel_botRow_exact (Q := P₁) c₂ p₂ hc₂ hp₂ hex₂, hφ, hψ⟩
