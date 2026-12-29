/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/GenuineChern/BundleBaseChangeTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.BundleBaseChangeDegreeOne
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicSectionPullback
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPullback
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.Schemes.FibreResidueField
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicCascade.Quasicoherent
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Regular.SMul
public import SchemeTheory.Divisors.AssociatedPoints.AffineLocalization
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Sheaves.CommRingCat
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import SchemeTheory.Divisors.Meromorphic.MeromorphicSections
public import Mathlib.RingTheory.Localization.BaseChange
public import SchemeTheory.Divisors.MeromorphicStalk.ModuleStalk
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsSheafification
public import Preliminaries.ModulesOnSites.DifferentialsComparisonMap
public import SchemeTheory.ChowHomologyAndChernClasses.ChernCap42.DivisorOfSection
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalence.FlatPullbackPrincipalDivisor
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.GenericFibre
public import Preliminaries.SheavesOfModules.LocallyFree
public import SchemeTheory.Divisors.Meromorphic.Denominators
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.LocalEquation
public import SchemeTheory.Divisors.Chow.ZeroSchemePullback.Factorization
public import SchemeTheory.Divisors.EffectiveCartierWeilDivisor
public import Mathlib.Data.ENat.BigOperators
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Homology.HomologySequence
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Dimension
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.HopkinsLevitzki
public import SchemeTheory.Divisors.Chow.ZeroSchemePullback.ZeroSchemeIdeal
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.Divisors.RegularImmersion.FlatAtDivisor
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.SheavesOfModules.StalkTensorRing
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import SchemeTheory.Divisors.Meromorphic.SectionTransport
public import SchemeTheory.CohomologyOfSchemes.CoherentKernel.Basic
public import SchemeTheory.Divisors.Reflexive.HullExtension
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.RingTheory.LocalProperties.Exactness
public import SchemeTheory.Divisors.AssociatedPointPrime.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.RegularSectionAssociatedPoints
public import SchemeTheory.Divisors.WeilDivisorClass.FirstChernClass
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Multiplicity
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.SupportSection
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.Support
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal
public import Preliminaries.SheavesOfModules.Colimits
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
public import SchemeTheory.PropertiesOfSchemes.StalkSupport
public import SchemeTheory.Divisors.Meromorphic.DenominatorRule
public import SchemeTheory.Divisors.Meromorphic.ConstantOnIntegral
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.PropertiesOfSchemes.UnitStalk
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Tactic
public import Preliminaries.MoreOnAlgebra.Equidimensional.FlatLocal
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.SimpleModule.Rank
public import Preliminaries.SitesAndSheaves.CechComplex
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Tactic.Abel
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Flat.Domain
public import Mathlib.RingTheory.Support
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.Function
public import Mathlib.Algebra.Module.Lattice
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.Existence
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.DimensionTheorem
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.Artinian.Basic
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Preliminaries.CommutativeAlgebra.Localization.FractionRing
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import SchemeTheory.Divisors.ExceptionalChart
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.Transform.GenericPoints
public import SchemeTheory.Varieties.GeometricFieldChange.QuasiFiniteCodimensionOne
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import SchemeTheory.Schemes.Glueing.ProjectiveLine
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import SchemeTheory.Schemes.Glueing.ProjectiveLineFiniteType
public import SchemeTheory.Schemes.Glueing.ProjectiveLineSeparated
public import SchemeTheory.Schemes.Glueing.ProjectiveLineUniversallyClosed
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import Mathlib.RingTheory.Polynomial.Ideal
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.Divisors.RegularImmersion.FibrePrincipalDictionary
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import SchemeTheory.Schemes.CoherentPushforwardCriteria.ClosureSubscheme
public import Preliminaries.Topology.Dimension.DimensionFunctionIsCatenary
public import SchemeTheory.Varieties.Defs.Dimension.NoetherianFibre
public import Preliminaries.CommutativeAlgebra.DimensionFormula.OneGeneratorStep
public import Preliminaries.CommutativeAlgebra.DimensionFormula.GeneratorInduction
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.LinearAlgebra.TensorAlgebra.Grading
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
public import SchemeTheory.ChowHomologyAndChernClasses.PointClosureFractionFieldOrder
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import SchemeTheory.Schemes.IdealSheafEqToHom
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.Schemes.IdealSheafInclusion
public import SchemeTheory.ChowHomologyAndChernClasses.DenominatorQuotients.ComponentOrder
public import Mathlib.AlgebraicGeometry.Scheme
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.MorphismsOfSchemes.Projective.BaseChange
public import SchemeTheory.Divisors.ProjectiveBundle.Proper
public import SchemeTheory.ConstructionsOfSchemes.SymAlgebraQcohPieces.Basic
public import SchemeTheory.ConstructionsOfSchemes.SymGenDegreeOne.ProjectiveBundleTwists
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.TautologicalMap
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.TwistPullbackIso

/-!
# Base change of the projective bundle of a finite locally free module, with its twist

Let `g : X' ⟶ X` be a morphism of schemes, `ℰ` a finite locally free module on `X` and `ℰ'` a
finite locally free module on `X'` identified with `g^*ℰ`. Then `𝐏(ℰ') = X' ×_X 𝐏(ℰ)` and the
twist `𝒪_{𝐏(ℰ)}(1)` pulls back to `𝒪_{𝐏(ℰ')}(1)` ([Stacks, Tag 01O3] for the symmetric algebra,
with the twists of [Stacks, Tag 01NR]). This file states that for the objects
`DCAG.Chow.bundle`, `DCAG.Chow.bundleProj` and `DCAG.Chow.bundleTwist`.

## Main results

* `DCAG.ProjectiveBundle.exists_chart_baseChangeHom`: the chart formula of the base-change
  morphism.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.ProjectiveBundle

open DCAG.SymGraded DCAG.AlgebraicGeometry.RelativeProj Opposite

variable {X X' : Scheme.{u}} (g : X' ⟶ X) (E : X.Modules) [E.IsQuasicoherent]
  (hqc : IsQuasicoherentPieces E) (E' : X'.Modules) [E'.IsQuasicoherent]
  (hqc' : IsQuasicoherentPieces E') (hE : E' ≅ (Scheme.Modules.pullback g).obj E)

/-- **The base-change morphism is chart-wise `Proj` of a graded ring map that is the pullback in
degree one.** Every point of `X'` has an affine neighbourhood `U'` mapping into an affine open `U`
of `X`, over which the base-change morphism is `Proj φ` on charts, for a graded ring map
`φ : Γ(U, Sym E) ⟶ Γ(U', Sym E')` that carries a degree-one section `x` of `E` to the restriction
of its pullback, read in `E'` through `hE`. -/
theorem exists_chart_baseChangeHom (x' : X') :
    ∃ (U' : X'.Opens) (hU' : IsAffineOpen U') (_ : x' ∈ U') (U : X.Opens)
      (hU : IsAffineOpen U) (hUU' : U' ≤ g ⁻¹ᵁ U)
      (φ : (schemeSheafGradedAlgebra E hqc).grading U →+*ᵍ
        (schemeSheafGradedAlgebra E' hqc').grading U')
      (hφ : HomogeneousIdeal.irrelevant ((schemeSheafGradedAlgebra E' hqc').grading U') ≤
        (HomogeneousIdeal.irrelevant ((schemeSheafGradedAlgebra E hqc).grading U)).map φ),
      (relativeProj (schemeSheafGradedAlgebra E' hqc')).chart U' hU' ≫
          baseChangeHom g E hqc E' hqc' hE =
        AlgebraicGeometry.Proj.map φ hφ ≫
          (relativeProj (schemeSheafGradedAlgebra E hqc)).chart U hU ∧
      ∀ x : Γ(E, U), φ (DirectSum.of ((schemeSheafGradedAlgebra E hqc).sectionPieces U) 1
          ((Scheme.Modules.symmetricAlgebraGen X E).val.app (op U) x)) =
        DirectSum.of ((schemeSheafGradedAlgebra E' hqc').sectionPieces U') 1
          ((Scheme.Modules.symmetricAlgebraGen X' E').val.app (op U')
            (E'.val.map (homOfLE hUU').op
              (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ hE.inv).val.app
                (op U) x))) := by
  obtain ⟨W, W', h, hx⟩ := exists_affineZariskiSite_le_preimage g x'
  exact ⟨W'.toOpens, W'.2, hx, W.toOpens, W.2, h, baseChangeGradedHom g E hqc E' hqc' hE W W' h,
    irrelevant_le_baseChangeGradedHom g E hqc E' hqc' hE W W' h,
    chart_baseChangeHom g E hqc E' hqc' hE W W' h,
    baseChangeGradedHom_of_one g E E' hE hqc hqc' W W' h⟩

end DCAG.ProjectiveBundle

end
