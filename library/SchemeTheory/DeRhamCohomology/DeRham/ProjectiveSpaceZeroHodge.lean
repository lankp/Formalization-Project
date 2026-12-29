/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/ProjectiveSpaceZeroHodge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedForgetColimits
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraMonoidalAdjunction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFiniteType
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import SchemeTheory.Schemes.QuasiCoherentSheaves.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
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
public import Mathlib.RingTheory.Kaehler.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentials.Basic
public import SchemeTheory.Descent.SectionsPullbackComparison.PullbackSection
public import SchemeTheory.MorphismsOfSchemes.Differentials.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
public import Preliminaries.DerivedCategories.TotalComplexQuasiIsoShift
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicGlobalSections
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.Factorizations.CM5a
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Order.Int.ConditionallyCompleteOrder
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
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.CechTotalComplex.InjectiveQuasiIso
public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.InjectiveVanishing
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.ComparisonToDerivedSections
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.CohomologyOfSheaves.CechDerivedComparison.ConnectingMorphism.ExtendedHomologyDelta
public import Preliminaries.CohomologyOfSheaves.CechDerivedComparison.ConnectingMorphism.MappingConePlusDelta
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Category.TopCat.Basic
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOfSheaves.CechDerived.CechIsTheDerivedFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Preliminaries.CohomologyOfSheaves.CechDerivedEffaceability.EffaceabilityInput
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.PresheafOfModules
public import Preliminaries.Categories.Abelian.DeltaFunctor.Transport
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Tactic.Abel
public import Preliminaries.DerivedCategories.Resolution.InjectiveResolution
public import Preliminaries.SitesAndSheaves.CechComplex
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.Topology.Sheaves.Sheaf
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.Algebra.Homology.TotalComplex
public import Preliminaries.DerivedCategories.TricomplexRotation
public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Preliminaries.DerivedCategories.StupidTruncation
public import Preliminaries.DerivedCategories.RightDerivedDelta
public import SchemeTheory.MorphismsOfSchemes.Differentials.DifferentialMap
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Topology.Sheaves.LocallySurjective
public import SchemeTheory.AlgebraicCurves.GlueingSquishing.GlueingPicardSequence
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DualNumber
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Derivation.Basic
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.Varieties.PicSurjectiveFinite.Basic
public import SchemeTheory.Varieties.ProperGeomConnected.Basic
public import Preliminaries.CohomologyOfSheaves.Torsors.GeneratorsOfARankOneModule
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Topology.Sheaves.Forget
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import Preliminaries.ModulesOnSites.Sheaf.TensorProductRightExact
public import Preliminaries.ModulesOnSites.Sheaf.TensorEncodings
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPresentationExact
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorStalkUngraded
public import SchemeTheory.DeRhamCohomology.ProjEulerSequence.StructureMorphism
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Module
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Away
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Mathlib.RingTheory.Smooth.Kaehler
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.TwistTrivialization
public import SchemeTheory.DeRhamCohomology.ProjEulerSequence.Contraction
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.ZeroTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Comparison
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.BiproductStalk
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Retract
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOfModules.LocallyFree
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalk.Scheme
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Basis.Basic
public import SchemeTheory.PropertiesOfSchemes.ProjPolyChart.Cover
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.CommutativeAlgebra.DeRham.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Preliminaries.SheavesOfModules.Differentials
public import Preliminaries.SheavesOfModules.Differentials.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.WedgeFiltrationArrow
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistDegreeOneCover.Basic
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistRank.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistRank.ExteriorPowerSum
public import SchemeTheory.CohomologyOfSchemes.SerreComputation
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import Mathlib.RingTheory.Localization.Basic
public import Preliminaries.MoreOnAlgebra.Derivation.Extension
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.GradedAlgebra.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Algebra.Order.AddTorsor
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.SliceSiteComparison
public import Preliminaries.ModulesOnSites.Sheaf.Algebras
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Sets.Opens
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.Injectives.Sheaf.AbelianSheavesOnSpace
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CohomologyPresheafLocallyZero
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.SheavesOfModules.ProjEulerSequence.KoszulContraction
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.ModelComparison
public import SchemeTheory.CohomologyOfSchemes.GlobalFunctions

/-!
# Projective space `ℙⁿ_A` indexed by every `n ≥ 0`, and the Hodge cohomology of `ℙ⁰_A`

Let `A` be a commutative ring, `n ≥ 0` and `ℙⁿ_A = Proj A[T₀, …, Tₙ]` with its structure morphism
`ℙⁿ_A ⟶ Spec A`. This file defines the Hodge cohomology `H^q(ℙⁿ_A, Ωᵖ)` for every `n ≥ 0`, agreeing
by definition at `n = m + 1` with that of
`StacksFrontier.AlgebraicGeometry.DeRham.ProjectiveSpaceHodgeCohomology`
(`projectiveHodgeCohomology_succ`), and proves:

* `Ωᵖ_{ℙⁿ_A/A} = 0` for `p > n`, for every `n ≥ 0` (`isZero_projectiveForms_of_lt`);
* `H^q(ℙ⁰_A, Ωᵖ) = 0` unless `p = q = 0` (`isZero_projectiveHodgeCohomology_zero`,
  `isZero_hypercohomology_projectiveForms_zero`);
* the unit section `1` is a basis of the free rank-one `A`-module `H⁰(ℙⁿ_A, Ω⁰)`, for every
  `n ≥ 0` (`exists_basis_sectionClass_projectiveUnitForm`,
  `exists_basis_projectiveHodgeCohomology_unitForm`).

Each is stated in both readings of cohomology the library uses: right derived functors of global
sections, and hypercohomology of the sheaf placed in degree zero, related by
`projectiveHodgeCohomologyIso`.

It also records, for every `n ≥ 0`, the invertibility of `𝒪(1)`, its class in `Pic(ℙⁿ_A)` and its
Hodge first Chern class `c₁^{Hodge}(𝒪(1))` of [Stacks, Tag 0FLE], which at `n = m + 1` are those of
`StacksFrontier.AlgebraicGeometry.DeRham.ProjectiveSpaceHodgeCohomology` by definition
(`projectiveHodgeFirstChernClass_succ`).

## Main definitions

* `DCAG.AlgebraicGeometry.ProjectiveSpaceHodge.projectiveSpace`: `ℙⁿ_A`, for every `n ≥ 0`.

## Main results

* `DCAG.AlgebraicGeometry.ProjectiveSpaceHodge.isInvertible_projectiveTwistingSheafOne`: `𝒪(1)`
  is invertible on `ℙⁿ_A`, for every `n ≥ 0`.

## References

* [Stacks Project, Tag 0FMI](https://stacks.math.columbia.edu/tag/0FMI)
* [Stacks Project, Tag 0FLE](https://stacks.math.columbia.edu/tag/0FLE)
* [Stacks Project, Tag 01MT](https://stacks.math.columbia.edu/tag/01MT)
* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)
universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.AlgebraicGeometry.ProjectiveSpaceHodge

open DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.AlgebraicGeometry.ProjEulerSequence
open DCAG.ProjectiveSpace.Cohomology

variable (A : Type u) [CommRing A] (n : ℕ)

/-! ### Projective space, its differential forms and their cohomology, for every `n ≥ 0` -/

section Setting

/-- `ℙⁿ_A = Proj A[T₀, …, Tₙ]`, for every `n ≥ 0`. At `n = m + 1` it is `projSpace A m`. -/
abbrev projectiveSpace : Scheme.{u} := AlgebraicGeometry.Proj (polyGrading A n)

end Setting

/-! ### `𝒪(1)` and its Hodge first Chern class, for every `n ≥ 0` -/

section ChernClass

/-- **`𝒪(1)` is an invertible sheaf on `ℙⁿ_A`**, for every `n ≥ 0` [Stacks, Tag 01MT]. -/
theorem isInvertible_projectiveTwistingSheafOne :
    DCAG.SheafOfModules.IsInvertible (projectiveSpace A n).toRingedSpace.presheaf
      (DCAG.RingedSpace.structureIsSheaf (projectiveSpace A n).toRingedSpace)
      (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading A n) 1) :=
  (DCAG.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible _ _ _).mpr
    (DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertible_twistingSheaf
      (polyGrading A n) (DCAG.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading A n) 1)

end ChernClass

end DCAG.AlgebraicGeometry.ProjectiveSpaceHodge

end
