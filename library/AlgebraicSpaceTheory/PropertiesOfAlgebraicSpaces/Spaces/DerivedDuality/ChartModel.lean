/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedDuality/ChartModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorMonoidalClosed
public import Preliminaries.DerivedCategories.DerivedCategory.ExactDerivedHomologyComposition
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SchemeBiduality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeOpenComplexModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeIsoModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionUpperShriekDualizing
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomRestriction
public import Preliminaries.CohomologyOnSites.DerivedLocality.InvertibilityOnACovering
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Coherence
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomSourceTriangulated
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.CohomologyOnSites.TorAmplitude.IntervalDescent
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.QuasiCoherent.AffineIsoCriterion
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.ModulesOnSites.Topologies.CoherentKernelOnSite
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.ModuleTypesUnderEquivalence
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomTriangulated
public import Preliminaries.CohomologyOnSites.InternalHom.SheafHomSiteEquivalence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelFinitePresentation
public import Preliminaries.DerivedCategories.DerivedQCoh.DerivedEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalenceClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleSmallModelPullbackExact
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedToposHom
public import Preliminaries.ModulesOnSites.RingedToposSmallModel
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorComparison
public import SchemeTheory.TopologiesOnSchemes.EtaleCohomology.PointsOtherTopologies.SmallEtale
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackToposUnitorCoherence
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackCoherence
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictSheafTensorAgree
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackTensorAlongASiteMorphism
public import Preliminaries.MoreOnAlgebra.MapHomologicalComplexMonoidal
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorTotalSquare
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategory
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.MapDerivedCategoryMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkTensorSheafifyLocallySmall
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAcyclic
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.SitesAndSheaves.Point.ConservativeFamily
public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
public import Preliminaries.MoreOnAlgebra.TotalComplexTransport
public import Preliminaries.SitesAndSheaves.Category.ModuleCat.Sheaf.StalkInverseImageModules
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackOnRingedSpaces
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.CohomologyOnSites.DerivedPullback.KFlatPullbackAlongRingedTopoi
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Module.FinitePresentation
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.KFlat.Bifunctor
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.Embedding.TruncGE
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.DerivedCategories.Embedding.TruncLEDegreewise
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Preliminaries.MoreOnAlgebra.KFlat.Basic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import Preliminaries.MoreOnAlgebra.KFlat.AcyclicKFlat
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatSheafification
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Sites.Localization
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.FinallySmall
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Mathlib.CategoryTheory.Limits.Types.Coequalizers
public import Mathlib.CategoryTheory.Limits.Elements
public import Preliminaries.SitesAndSheaves.Density
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Preliminaries.MoreOnAlgebra.ExtendScalars.AlongARingIsomorphism
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence
public import Preliminaries.CohomologyOnSites.InternalHom.PseudoCoherentHomComparison
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingSourceNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingInternalHomNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryTargetNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsTargetNaturality
public import Preliminaries.Categories.Monoidal.Rigid
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurrySourceNaturality
public import Preliminaries.CohomologyOnSites.Monoidal.InterfaceDerivedTensorComparison
public import Preliminaries.CohomologyOnSites.Perfect.DualityPairing
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackLocality
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomEquivalenceTransport
public import Preliminaries.Categories.Monoidal.InternalHomOfDualizable
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedRestrictionMonoidal
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitIso
public import Preliminaries.SitesAndSheaves.CoversTopRefinement
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Sites.LocallySurjective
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
public import Preliminaries.ModulesOnSites.QcohRestrictEquiv.IsoLocality
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedPullbackOfInternalHom
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualLeftDual
public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import Preliminaries.CohomologyOfSheaves.RingedSpace.KFlatResolution
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatDerivedBifunctorOnModels
public import Preliminaries.CohomologyOnSites.DerivedTensor.CanonicalBifunctorComparison
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedTensorReseatConstraints
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFinitePresentation
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedEquivalence
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedPushforward
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleVanishing
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
public import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleComparison
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStructureSheaf
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.ModulesOnSites.Sheaf.TensorFiniteness
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Preliminaries.CohomologyOnSites.PseudoCoherent.CohomologyBoundedAbove
public import Preliminaries.CohomologyOnSites.PseudoCoherent.CoherentModules
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Summands
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.InternalHom.DerivedBoundedBelow
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentFiniteType.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent

/-!
# The model of a represented algebraic space is the model of its scheme

Let `U` be an object of the big fppf site over `S`, with scheme `T`. The equi-universe model of
the small étale ringed site of the algebraic space `h_U`
(`AlgebraicGeometry.Space.smallEtaleModelRingedSite`) and the equi-universe model of the small
étale ringed site of the scheme `T` (`AlgebraicGeometry.SmallEtale.modelSite`) are equivalent
ringed sites: both are models of the small étale site of `T` (Stacks 04M0 for a representable
algebraic space), and the equivalence carries one structure sheaf to the other.

## References

* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The inverse of the represented comparison is a dense subsite inclusion. -/
instance representedSmallEtaleEquivalence_inverse_isDenseSubsite :
    (representedSmallEtaleEquivalence B S hS U).inverse.IsDenseSubsite
      (representedSchemeSmallEtaleTopology B S hS U)
      (SmallEtale.topology B S hS (yoneda.obj U)) := by
  rw [← representedSmallEtaleEquivalence_topology B S hS U]
  exact inferInstanceAs ((representedSmallEtaleEquivalence B S hS U).symm.functor.IsDenseSubsite
    (representedSchemeSmallEtaleTopology B S hS U)
    ((representedSmallEtaleEquivalence B S hS U).symm.inverse.inducedTopology
      (representedSchemeSmallEtaleTopology B S hS U)))

/-- The identification of the structure sheaves of `h_U` and of its scheme is invertible. -/
instance isIso_representedStructureMap : IsIso (representedStructureMap B S hS U) := by
  have h : (sheafToPresheaf _ RingCat.{u}).map (representedStructureMap B S hS U) = 𝟙 _ := rfl
  have : IsIso ((sheafToPresheaf _ RingCat.{u}).map (representedStructureMap B S hS U)) := by
    rw [h]; exact IsIso.id _
  exact isIso_of_fully_faithful (sheafToPresheaf _ RingCat.{u}) _

end AlgebraicGeometry.Space
