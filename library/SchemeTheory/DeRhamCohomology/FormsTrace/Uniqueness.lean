/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormsTrace/Uniqueness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Surjective
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import SchemeTheory.Schemes.QuasiCoherentSheaves.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.AffineTensor
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.CommutativeAlgebra.SymmetricPower.BaseChange
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerPresheafModel
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Sectionwise
public import Preliminaries.CommutativeAlgebra.ExteriorPower.BaseChange
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerPresheafModel
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPowerComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFunctorial
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeLocality.AffineCase
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import Preliminaries.ModulesOnSites.RingedSite
public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import Preliminaries.ModulesOnSites.Sheaf.DifferentialsPresheafFunctorial
public import SchemeTheory.MorphismsOfSchemes.Differentials.DifferentialMap
public import SchemeTheory.DeRhamCohomology.DeRham.ExteriorPowerPullback
public import SchemeTheory.Schemes.PullbackSections.Affine
public import SchemeTheory.Schemes.QuasiCoherent.AffineLocalFree
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerProdSheaf
public import SchemeTheory.Schemes.QuasiCoherent.TildeTensorComparison
public import Preliminaries.CommutativeAlgebra.ExteriorPower.Wedge
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import SchemeTheory.Divisors.ConormalAlgebra.GradedPullback
public import SchemeTheory.Divisors.NormalSheaf
public import SchemeTheory.Schemes.AffineOpenSectionsBaseChange.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.RingHom.Smooth
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import Preliminaries.SheavesOfModules.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import Preliminaries.CommutativeAlgebra.Kaehler.JacobiZariski
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import SchemeTheory.MorphismsOfSchemes.Differentials.FormallyUnramified
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Localization.Away.Basic
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Preliminaries.MoreOnAlgebra.FinitePresentation.Transport
public import SchemeTheory.MoreOnMorphisms.Smooth.CotangentQuasicoherent
public import Mathlib.AlgebraicGeometry.Gluing
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSheafQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic
public import Preliminaries.CommutativeAlgebra.CechAcyclicity
public import SchemeTheory.MorphismsOfSchemes.Differentials.BaseChange
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.ComparisonSections
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPow
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleBraidingSelf
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Ample.DescentStep
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Mathlib.Data.Int.Init
public import Preliminaries.SheavesOfModules.Ample.AmpleCriteria
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced
public import SchemeTheory.Varieties.ProjectiveSpace.HyperplaneTwistSequence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaRestrictionSections
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Contraction
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.RelativeConormal
public import Mathlib.RingTheory.Smooth.Kaehler
public import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Det
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Invertible
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Localization
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.RankStrata
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Finiteness.Prod
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.ShortExact.ProdDeterminant
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.ShortExact.Construction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.Flat.Equalizer
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.RelativeDualizingBaseChangeVanishing
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.RingTheory.Kaehler.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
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
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.TorAmplitude.DerivedComparison
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Module
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Triangle
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldExtension
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Defs
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Ideal.CotangentBaseChange
public import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension.Defs
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Regular.Free
public import Mathlib.RingTheory.Regular.ProjectiveDimension
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension.FiniteResolution
public import Preliminaries.MoreOnAlgebra.Perfect.Module
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.ProjectiveDimension.AuslanderBuchsbaum
public import Preliminaries.CommutativeAlgebra.Depth.AlgebraMap
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Preliminaries.MoreOnAlgebra.Ideal
public import Preliminaries.CommutativeAlgebra.Sequence.Regular.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.RingTheory.Extension.Cotangent.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Preliminaries.MoreOnAlgebra.TwoTermComplex.BaseChange
public import Preliminaries.MoreOnAlgebra.Flat
public import Preliminaries.MoreOnAlgebra.PerfectPresentation
public import Preliminaries.MoreOnAlgebra.RingTheory.Regular.Quasiregular
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Preliminaries.CommutativeAlgebra.NaiveCotangent.Localization
public import Mathlib.RingTheory.Jacobson.Artinian
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Defs
public import Preliminaries.CommutativeAlgebra.Syntomic.SyntomicAt
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.Algebra.Module.SnakeLemma
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Relative
public import Preliminaries.CommutativeAlgebra.Different.Formula.SquarePresentation
public import Preliminaries.CommutativeAlgebra.Syntomic.RelativeGlobalCompleteIntersection
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.RingHom.OpenImmersion
public import Mathlib.RingTheory.Localization.BaseChange
public import SchemeTheory.MoreOnFlatness.Flattening.PureSpreadoutLocalizedFibre
public import Mathlib.RingTheory.TensorProduct.Free
public import Preliminaries.CommutativeAlgebra.TensorAlgebra.SemilinearMap
public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.MorphismsOfSchemes.Syntomic.RingHomProperty
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentials.Basic
public import SchemeTheory.Descent.SectionsPullbackComparison.PullbackSection
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraFunctoriality
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
public import SchemeTheory.ConstructionsOfSchemes.GluedTwistAlgebra.Assemble
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistQcoh.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDegreeZeroIso
public import Preliminaries.ModulesOnSites.Sheaf.PullbackGradedAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerInteger
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentPullback
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import Mathlib.CategoryTheory.Category.Basic
public import Preliminaries.SheavesOfModules.TensorPowerAssoc.Integer
public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleUnique
public import Mathlib.Algebra.Category.Ring.Constructions
public import SchemeTheory.GroupoidSchemes.FieldExtensionEvaluation
public import SchemeTheory.GroupoidSchemes.Basic
public import SchemeTheory.Divisors.Groupoids.FittingIdealSheaf
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import Mathlib.RingTheory.Trace.Basic
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.CommutativeAlgebra.DeRham.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Preliminaries.MoreOnAlgebra.Pushout.AffineGluing
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import SchemeTheory.MoreOnMorphisms.Pushout.ClosedImmersionIntegral
public import SchemeTheory.MoreOnMorphisms.Pushout.SchemePushout
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.HasColimits
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Preliminaries.SheavesOfModules.Differentials
public import Preliminaries.SheavesOfModules.Differentials.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerDegreeOne
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.DerivedCategories.StupidTruncation
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.LerayForDerivedSections
public import Preliminaries.CohomologyOfSheaves.Leray.AbelianSheafSpectralSequence
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialQuasiIso
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis
public import SchemeTheory.Divisors.Morphisms.FiniteLocallyFree.Norm
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedFinite
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import SchemeTheory.MorphismsOfSchemes.SyntomicBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Basic
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import SchemeTheory.MorphismsOfSchemes.Smooth.LocusBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
public import Mathlib.RingTheory.Unramified.Locus
public import Preliminaries.CommutativeAlgebra.Support.Basic
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.RingHom.Flat
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.MorphismsOfSchemes.Smooth.AtPoint
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Etale.Descent
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
public import Mathlib.RingTheory.Smooth.Basic
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.FaithfullyFlatModel
public import Preliminaries.CommutativeAlgebra.Sequence.RegularLocus
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.FiniteTypeModel
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.DirectedModel
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.UniverseTransport
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.FinitePresentation.FiniteTypeSystem
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Specialization
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Semicontinuity
public import Preliminaries.CommutativeAlgebra.RelativeDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Basic
public import Preliminaries.CommutativeAlgebra.Syntomic.Morphisms
public import Preliminaries.CommutativeAlgebra.MvPolynomial.MaximalIdeal
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Flat.OpenFlatLocus
public import Preliminaries.CommutativeAlgebra.QuasiFinite.Locus
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.DimensionCriterion
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.Depth
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.ReesExchange
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.LocalRingMap
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Artinian.Basic
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.LocalRing
public import Preliminaries.CommutativeAlgebra.Henselian.Criteria
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.EtaleSection
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.QuasiFiniteSplit
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.ArtinianIdempotents
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.ProductOfLocalRings
public import Preliminaries.CommutativeAlgebra.Etale.LocalStructure
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.HenselianRetraction
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.IndEtale
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Preliminaries.CommutativeAlgebra.Nagata.PowerSeries
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.Tactic.ReduceModChar
public import Preliminaries.CommutativeAlgebra.Smooth.Reduced
public import Preliminaries.CommutativeAlgebra.Localization.AtPrimeQuotient
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Smooth.Fiber
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.LocalCriterion
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.GlobalFromLocal
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.Criterion
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Abel
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Etale.StandardEtale
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Preliminaries.CommutativeAlgebra.Flat.RegularSequenceOverBase
public import Preliminaries.MoreOnAlgebra.FlatQuotient
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Smooth.SmoothAt
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Preliminaries.MoreOnAlgebra.Descent
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.RingTheory.Extension.Cotangent.LocalizationAway
public import Mathlib.RingTheory.Flat.Localization
public import Preliminaries.CommutativeAlgebra.TensorAlgebra.Localization
public import Mathlib.RingTheory.Extension.Cotangent.Basis
public import Preliminaries.CommutativeAlgebra.Syntomic.BaseChange
public import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.PowerConditions
public import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.BaseChange
public import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.GenerationCriteria
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Preliminaries.CommutativeAlgebra.Flat.NonZeroDivisors
public import Mathlib.RingTheory.Localization.NormTrace
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.FiberCriterion
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Unramified.Basic
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialImage
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjointPullPush
public import Preliminaries.ModulesOnSites.ToposThickening.RestrictScalarsEssentialImage
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.Basic
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposLowerShriekUnit
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Coequalizers
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Preliminaries.SitesAndSheaves.Density
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Adjunction.Comma
public import SchemeTheory.PropertiesOfSchemes.IdealPowerAnnihilator
public import SchemeTheory.Schemes.TorsionQuasicoherent.Local
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Properties
public import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceChartRatio.Basic
public import SchemeTheory.DiscriminantsAndDifferents.Morphisms.Syntomic.QuasiFinite
public import SchemeTheory.DiscriminantsAndDifferents.TraceElement

/-!
# Uniqueness of trace maps on forms

This file proves the uniqueness half of Stacks, Lemma 0FLB: a rule
`f ↦ Θ^p_{Y/X} : f_*Ω^p_{Y/ℤ} ⟶ Ω^p_{X/ℤ}` on finite syntomic morphisms satisfying condition (1)
(composition with `Ω^p_X ⊗ f_*𝒪_Y → f_*Ω^p_Y` is `id ⊗ Trace_f`) and condition (2) (compatibility
with base change) is unique.

The source's proof: the question is local on `X`, so we may assume `X` affine and `Y → X` the
base change of a universal chart, along which (2) pulls the maps back; over the universal chart
the maps are determined by (1), since the discriminant is a nonzerodivisor on the forms of the
base and a power of it kills the relative differentials.

Concretely, two such rules agree on every framed affine open `U` of `X`
(`DCAG.FormsTrace.isBasis_framedOpens`), which form a basis. If `Γ(Y, f⁻¹U) = 0` there is
nothing to prove. Otherwise a frame `F` of `B = Γ(Y, f⁻¹U)` over `A = Γ(X, U)` presents `B/A` as
the base change of the base change `S/R` of the universal family to a polynomial ring `R` over a
universal chart, along a surjection `R → A`. Then:

* on `g : Spec S ⟶ Spec R` condition (1) on global sections says that the two families of maps of
  rings are trace maps on forms (`DCAG.FormsTrace.IsFormsTrace`); transported to `S/R`, where
  the discriminant is a nice element, they coincide
  (`AlgebraicGeometry.FormsTraceRule.app_top_eq_of_isNiceElement`);
* condition (2) for the cartesian square `Spec B → Spec S` over `Spec A → Spec R` transfers this
  to `Spec B → Spec A`, every form of `B` being the restriction of a form of `S`
  (`AlgebraicGeometry.FormsTraceRule.app_eq_of_isPullback_of_surjective`);
* condition (2) for the cartesian square `Spec B → Y` over `Spec A → X` given by the open
  immersions of `U` and `f⁻¹U` transfers it to `f` over `U`, pulling forms back along
  `Spec A → X` being injective over `U`
  (`AlgebraicGeometry.FormsTraceRule.app_eq_of_isPullback_of_injective`).

## Main results

* `AlgebraicGeometry.isPullback_fromSpec`: the cartesian square of an affine open and its preimage.

## References

* [Stacks Project, Tag 0FLB](https://stacks.math.columbia.edu/tag/0FLB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace AlgebraicGeometry

/-- **The cartesian square of an affine open and its preimage**: for affine opens `U ⊆ X` and
`f⁻¹U ⊆ Y`, the square `Spec Γ(Y, f⁻¹U) → Y` over `Spec Γ(X, U) → X` (the canonical open
immersions) with vertical maps `f` and `Spec(f.app U)` is cartesian. -/
theorem isPullback_fromSpec {X Y : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    IsPullback hV.fromSpec (Spec.map (f.app U)) f hU.fromSpec := by
  have hsq : Spec.map (f.app U) ≫ hU.isoSpec.inv = hV.isoSpec.inv ≫ f ∣_ U := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, morphismRestrict_ι]
    have h := IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl
    rwa [← Scheme.Hom.app_eq_appLE] at h
  have s : IsPullback hV.isoSpec.inv (Spec.map (f.app U)) (f ∣_ U) hU.isoSpec.inv :=
    IsPullback.of_horiz_isIso ⟨hsq.symm⟩
  exact s.paste_horiz (isPullback_morphismRestrict f U).flip

end AlgebraicGeometry

end
