/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/CurveChowZeroDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import SchemeTheory.ChowHomologyAndChernClasses.ChernCap42.DivisorOfSection
public import Mathlib.AlgebraicGeometry.FunctionField
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Sheaves.CommRingCat
public import Preliminaries.Tags.StacksAttribute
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
public import SchemeTheory.Divisors.Meromorphic.Denominators
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import Mathlib.Topology.LocallyFinite
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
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
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicCascade.Quasicoherent
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Regular.SMul
public import SchemeTheory.Divisors.AssociatedPoints.AffineLocalization
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.LocalEquation
public import SchemeTheory.Divisors.Chow.ZeroSchemePullback.Factorization
public import SchemeTheory.Divisors.EffectiveCartierWeilDivisor
public import SchemeTheory.AlgebraicCurves.GenusOne.TwistDimensions
public import SchemeTheory.Divisors.DivisorPicardClass
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Nakayama
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.BigOperators.Finprod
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
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalence.FlatPullbackPrincipalDivisor
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.GoodElement
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DimensionDrop
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.RegularSequenceExtension
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.AlgebraicGeometry.Stalk
public import SchemeTheory.Divisors.ReesAlgebra.AffineCharts
public import SchemeTheory.Divisors.CanonicalSectionNonvanishing
public import SchemeTheory.Divisors.MeromorphicSectionsConstant
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.Divisors.ConstantGenericStalk
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Divisors.ZeroSchemeCanonicalSection
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import SchemeTheory.Varieties.Curve.NonpositiveDegreeSection
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import SchemeTheory.Divisors.Meromorphic.SectionTransport
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import SchemeTheory.PicardSchemesOfCurves.CurveDegreeHom
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicSectionPullback
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPullback
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.Schemes.FibreResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.Schemes.Glueing.ProjectiveLine
public import SchemeTheory.Divisors.IdealSheafSections
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import SchemeTheory.Schemes.Glueing.ProjectiveLineFiniteType
public import SchemeTheory.Schemes.Glueing.ProjectiveLineSeparated
public import SchemeTheory.Schemes.Glueing.ProjectiveLineUniversallyClosed
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import Mathlib.RingTheory.Polynomial.Ideal
public import SchemeTheory.Divisors.RegularImmersion.FibrePrincipalDictionary
public import Mathlib.Algebra.MvPolynomial.Equiv
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.Schemes.CoherentPushforwardCriteria.ClosureSubscheme
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import SchemeTheory.Schemes.BaseChange.Points
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericResidueField
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Finiteness.Nakayama
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import Preliminaries.CommutativeAlgebra.Blowup.Affine
public import Preliminaries.CommutativeAlgebra.Blowup.Basic
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import SchemeTheory.ChowHomologyAndChernClasses.FlatPullbackCycles.SchemeTheoreticImage
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation.Base
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveLineDivisorDegree.Degree
public import SchemeTheory.Varieties.CurveDegreeTensor.Cohomological
public import SchemeTheory.Divisors.EffectiveCartier.Decomposition
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.Varieties.AmpleReducedDimensionOne.Extension
public import SchemeTheory.Divisors.InvertibleSheafGeneral
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import SchemeTheory.Varieties.HQuasiProjectiveDimensionOne.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.HopkinsLevitzki
public import SchemeTheory.Divisors.Chow.ZeroSchemePullback.ZeroSchemeIdeal
public import SchemeTheory.Divisors.RegularImmersion.FlatAtDivisor
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.SheavesOfModules.StalkTensorRing
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import SchemeTheory.ChowHomologyAndChernClasses.Degrees.ZeroCycleDegree
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.JacobsonDimension
public import Mathlib.RingTheory.SimpleRing.Field
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.Field
public import SchemeTheory.Varieties.Defs.Dimension.Catenary
public import SchemeTheory.RelativeCycles.Chow.RelativeCycles.ModuleFamily
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.LocalRing
public import Preliminaries.CommutativeAlgebra.Separable.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.GenericFibre
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
public import SchemeTheory.Varieties.Geometrically.PullbackStalk
public import SchemeTheory.Varieties.Geometrically.Reduced
public import Preliminaries.CommutativeAlgebra.PurelyInseparable.BaseChange
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.CommutativeAlgebra.Noetherian.TensorProduct
public import Preliminaries.CommutativeAlgebra.Smooth.Field
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.Topology.Irreducible.GenericPoints
public import SchemeTheory.MorphismsOfSchemes.F6Rank128.FiberDimension
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import SchemeTheory.Varieties.Defs.Fibre
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.FieldTheory.SeparableClosure
public import SchemeTheory.ConstructionsOfSchemes.F6Rank128.FiberResidueField
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FibreCardinality
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFiniteUniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueDegreeBound
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.Varieties.Defs.Dimension.SpecializationTrdeg
public import Preliminaries.Topology.Separation.IsolatedPoint
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Artinian.Ring
public import Preliminaries.CommutativeAlgebra.Artinian.Basic
public import SchemeTheory.Divisors.RegularSectionIntegral
public import SchemeTheory.Varieties.Curve.DivisorDegree
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Preliminaries.SheavesOfModules.SupportSection
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.Support
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DerivedCategories.DerivedCategory.KGroup
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Preliminaries.SheavesOfModules.LocallyFree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Abel
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Varieties.Basic
public import Preliminaries.Topology.Dimension.NowhereDense
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleKGroup
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerInvertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionMonoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Sheaf
public import Preliminaries.SheavesOfModules.SymmetricPullback.Iso
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionEuler.Basic
public import SchemeTheory.Varieties.ComponentMultiplicity.ZeroDimensional
public import SchemeTheory.Varieties.TwistedSheaf.EmptySupport
public import SchemeTheory.Varieties.Curve.Degree
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.FiltrationData
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.GenericStalk
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.NoetherianInduction
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.SubobjectChains
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissageGlue.Basic
public import SchemeTheory.Varieties.ComponentDegreeReduction.Basic
public import SchemeTheory.Varieties.ComponentDegrees.Basic
public import SchemeTheory.Varieties.ComponentDegrees.Rank
public import SchemeTheory.Varieties.Curve.Defs
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import SchemeTheory.CohomologyOfSchemes.EulerCharVanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.FiberRank.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import SchemeTheory.CohomologyOfSchemes.CurveTensorEulerUnit.IntegralDevissage
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.Varieties.ComponentMultiplicity.Reduced
public import SchemeTheory.PropertiesOfSchemes.UnitStalk
public import SchemeTheory.Varieties.CurveEulerBridge.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso
public import Preliminaries.CohomologyOfSheaves.Perfect.ProperFlatFamily.UniversalDirectImage
public import Preliminaries.SheavesOnSpaces.LocalCohomology.CoherentPushforwardCriterion.ClosedImmersionStalkVanishing
public import SchemeTheory.Varieties.TensorEulerZeroDim.FiniteRank
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist
public import SchemeTheory.Varieties.Curve.PullbackDegree
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.CurveDeltaDimension
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Trace.Defs

/-!
# Divisors in the image of `Pic(X) ⟶ CH_0(X)` on a curve

Let `k` be a field and let `X` be an integral proper curve over `k`. For an effective Cartier
divisor `D ⊆ X` the homomorphism `AlgebraicGeometry.curvePicardToChowZero` of
`StacksFrontier.AlgebraicGeometry.Picard.CurveChowZero` sends the Picard class of `𝒪_X(D)` to the
class of the zero-cycle `[D]_0`:

`c₁(𝒪_X(D)) ∩ [X]_1 = [D]_0`   in   `CH_0(X)`.

This is [Stacks, Tag 02SK] — `c₁(ℒ) ∩ [X] = [Z(s)]` for a nonzero global section `s` of an
invertible `ℒ` — applied to the canonical section `1_D` of `𝒪_X(D)`, whose zero scheme is `D`
itself by [Stacks, Tag 01X0].

Specialised to a `k`-rational point `x` of a smooth proper curve, where the reduced point is an
effective Cartier divisor, this says

`c₁(𝒪_X(x)) ∩ [X]_1 = [x]`,

the class `DCAG.WeilCohomology.rationalPointChowClass` of that point. Hence for two rational
points `x`, `x'` the difference `[x] - [x']` is the image under `curvePicardToChowZero` of the
Picard class of `𝒪_X(x) ⊗ 𝒪_X(x')^{-1}`, and that class has degree zero, since each of the two
point divisors has degree one.

## Main results

The elided prefix is `AlgebraicGeometry`.

* `invertibleCurveDegreeHom_divisorPicardClass_point` — the Picard class of a rational point has
  degree one.

## Implementation notes

**Why `[X]_1` sits at the grading it does.** [Stacks, Tag 02SK] is stated at a delta-dimension
`n` of `X`, with the cap product landing in degree `n - 1` and the fundamental cycle in degree
`n - 1 + 1`. For an integral scheme of topological dimension one over a field the
delta-dimension is one —
`AlgebraicGeometry.schemeDeltaDimension_eq_one_of_topologicalKrullDim_eq_one` — so the two
gradings are `0` and `1`, which is where
`AlgebraicGeometry.invertibleCurveChowZeroClass` takes them; the numerals are matched by
`norm_num` and no transport is used.

**The two cycles of a rational point.** A `k`-rational point `x` of `X`, that is a section of
the structure morphism, is a closed immersion, so it has a zero-cycle
`DCAG.WeilCohomology.rationalPointChowClass`. The divisor it cuts out is the *reduced* point
`Scheme.IdealSheafData.vanishingIdeal {x}`, a different closed subscheme of `X` with the same
ideal sheaf: `Spec k` is reduced, so the kernel ideal sheaf of `x` is the vanishing ideal of the
closure of its range, which is that point. Two closed immersions with the same kernel ideal sheaf
differ by an isomorphism of their sources over `X` (`IsClosedImmersion.isIso_lift`), and the
associated cycle of [Stacks, Tag 02QU] is invariant under such an isomorphism
(`DCAG.Chow.cycleAssociatedToClosedSubscheme_eq_of_iso`), so the two cycles are equal. No new
comparison is introduced.

**The hypothesis `h0`.** The geometric facts about a rational point on a smooth proper curve —
that it is closed, that the curve is integral of dimension one, and that the reduced point is an
effective Cartier divisor — are `AlgebraicGeometry.GenusOne.isClosed_point`,
`AlgebraicGeometry.GenusOne.isCurve` and `AlgebraicGeometry.GenusOne.isEffectiveCartierDivisor`,
which take `dim_k H⁰(X, 𝒪_X) = 1` as their hypothesis and no genus hypothesis at all. That is
the hypothesis carried here, and it holds for a geometrically irreducible curve. The degree of a
rational point is `AlgebraicGeometry.GenusOne.divisorInvertibleDegree_vanishingIdeal_point`,
which has the same hypotheses.

No tag is attached. [Stacks, Tag 02SK] is registered on the cap-product identity this file
applies, [Stacks, Tag 01X0] on the zero scheme of the canonical section, [Stacks, Tag 02QU] on
the associated cycle and [Stacks, Tag 01CX] on the Picard group; what is proved here is their
composite at a divisor and at a rational point.

## References

* [Stacks Project, Tag 02SK](https://stacks.math.columbia.edu/tag/02SK)
* [Stacks Project, Tag 01X0](https://stacks.math.columbia.edu/tag/01X0)
* [Stacks Project, Tag 02QU](https://stacks.math.columbia.edu/tag/02QU)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace DCAG.Chow
open DCAG.RingedSpace (structureIsSheaf)

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

/-! ### Rational points -/

/-- **A `k`-rational point has degree one**: the Picard class of the reduced point of a section
has degree one, which is
`AlgebraicGeometry.GenusOne.divisorInvertibleDegree_vanishingIdeal_point`. -/
theorem invertibleCurveDegreeHom_divisorPicardClass_point [SmoothOfRelativeDimension 1 f]
    (hdim : topologicalKrullDim X ≤ 1)
    (h0 : Module.finrank k (structureSheafCohomology f 0) = 1)
    (x : Spec (.of k) ⟶ X) (hx : x ≫ f = 𝟙 _) :
    haveI := GenusOne.isEffectiveCartierDivisor f h0 x hx
    invertibleCurveDegreeHom k f hdim (DCAG.Divisors.picardClass
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨{GenusOne.point x}, GenusOne.isClosed_point f x hx⟩ : Closeds X))) = 1 := by
  have := GenusOne.isEffectiveCartierDivisor f h0 x hx
  rw [invertibleCurveDegreeHom_picardClass k f hdim (DCAG.Divisors.invertibleSheaf' _)
    (DCAG.Divisors.isInvertible_invertibleSheaf_picard _)]
  exact GenusOne.divisorInvertibleDegree_vanishingIdeal_point f h0 x hx

end AlgebraicGeometry

end
