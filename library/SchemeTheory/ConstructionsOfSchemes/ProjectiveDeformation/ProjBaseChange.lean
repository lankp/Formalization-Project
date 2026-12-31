/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveDeformation/ProjBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionAssembly
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.ZeroDimensionalTestModules
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.OneStepReduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedDevissage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukaiPushforwardTriangulated
public import Preliminaries.Categories.Adjunction.MateOfInvertibleCounit
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.Functor.IsIsoMapOfHypothesis
public import Preliminaries.Categories.IsoNaturality
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.Categories.Subobject.Quotient
public import Preliminaries.CohomologyOfSheaves.BaseChange.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedFunctors.BoundedBelowComparison
public import Preliminaries.CohomologyOfSheaves.DerivedLocality.InvertibilityOnAnOpenCover
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnitCoherence
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChangeDerived
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackNatTransAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorOnModels
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMapUnderived
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangePasting
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompIsoLeftApp
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaStrictlyPerfect
public import Preliminaries.CohomologyOfSheaves.FinitePresentation
public import Preliminaries.CohomologyOfSheaves.GlueingComplexes.PullbackCoherence
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.RestrictionOnSchemes
public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.ExtSequence
public import Preliminaries.CohomologyOfSheaves.MayerVietorisAndLimits.BasisOfOpens
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TriangulatedSubcategory
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedTensorProduct
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.RestrictedPushforwardComposite
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictZero
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedTensorStalk
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Restriction
public import Preliminaries.CohomologyOfSheaves.TransportAlongAnIsomorphism
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparison
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.CohomologyOnSites.TorAmplitude.Stalks
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.DerivedCategories.AdjointsForExactFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorDegreeZero
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomologyFactorsh
public import Preliminaries.DerivedCategories.HomotopyCategory.Triangulated
public import Preliminaries.DerivedCategories.KGroup.Ring
public import Preliminaries.DerivedCategories.LocalizedModuleHomology
public import Preliminaries.DerivedCategories.Perfect.LimitHomDescent.System
public import Preliminaries.DerivedCategories.RightAdjointCoproducts
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyComp
public import Preliminaries.DerivedCategories.TopDegreeBaseChange.TopSingleProjection
public import Preliminaries.DifferentialGradedAlgebra.Module.BalancedTensorProduct
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleShift
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import Preliminaries.ModulesOnSites.ExtendScalarsBaseRing
public import Preliminaries.ModulesOnSites.FlatTensorProduct
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafification
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushPull
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictColimits
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerInvertible
public import Preliminaries.ModulesOnSites.Sheaf.TwistActionMorphism
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.MoreOnAlgebra.BaseChange.TorIndependence.PushoutBaseChange
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein
public import Preliminaries.MoreOnAlgebra.Dualizing.OverField
public import Preliminaries.MoreOnAlgebra.Dualizing.ResidueFieldShift
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.MoreOnAlgebra.KFlat.ChosenResolution
public import Preliminaries.MoreOnAlgebra.KFlat.RestrictFlat
public import Preliminaries.MoreOnAlgebra.KFlat.Single
public import Preliminaries.MoreOnAlgebra.LocalCohomology.DepthVanishing.Supported
public import Preliminaries.MoreOnAlgebra.MapHomologicalComplexMonoidal
public import Preliminaries.MoreOnAlgebra.PerfectPresentation
public import Preliminaries.MoreOnAlgebra.ProjResComplexFlat
public import Preliminaries.MoreOnAlgebra.RelativePseudoCoherentPolynomial
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.BaseChange
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.ColimitHom
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsSelfIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import Preliminaries.MoreOnAlgebra.TorAmplitude.SingleOfCanonical
public import Preliminaries.SetTheory.FlatSurjective
public import Preliminaries.SheavesOfModules.Blowup.TwistFlatness
public import Preliminaries.SheavesOfModules.Bridge.SchemeBridge
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RankDecomposition
public import Preliminaries.SheavesOfModules.EvaluationZero
public import Preliminaries.SheavesOfModules.PicardGroup.Basic
public import Preliminaries.SheavesOfModules.ProjF1Dehomogenization.UnitAlgebra
public import Preliminaries.SheavesOfModules.StalkRestrictOpenExactness
public import Preliminaries.SheavesOfModules.StalkRestrictScalars
public import Preliminaries.SheavesOfModules.StalkRestrictScalarsDerived
public import Preliminaries.SheavesOfModules.StalkTensor
public import Preliminaries.SitesAndSheaves.FiniteLimits
public import Preliminaries.SitesAndSheaves.Point.OfPrecoverage
public import Preliminaries.SitesAndSheaves.Point.OpensConservativeFamily
public import Preliminaries.SitesAndSheaves.Point.OpensPointModuleFiberStalk
public import Preliminaries.SitesAndSheaves.Topos.SpecialCocontinuousOfPrecoverage
public import SchemeTheory.AlgebraicAndFormalGeometry.Algebraization.CoherentTripleUnit
public import SchemeTheory.CohomologyOfSchemes.AmpleSurjectiveThickening.Basic
public import SchemeTheory.CohomologyOfSchemes.BaseChange.TorIndependence.GlobalBaseChange
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.AffineDegreeZero.Modules
public import SchemeTheory.CohomologyOfSchemes.IdealPowerQuotientSections
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.OpenImmersions
public import SchemeTheory.CohomologyOfSchemes.MoreMorphisms.ThickeningMorphism.QuasiAffineAscent
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperSupport
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Support.SchemeTheoreticCoherent
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.FiniteFibres
public import SchemeTheory.CohomologyOfSchemes.ProperLimitStage.NoetherianChow
public import SchemeTheory.CohomologyOfSchemes.QcohShortExact.MayerVietorisInjective
public import SchemeTheory.CohomologyOfSchemes.RelativeCechAcyclic.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.AlgebraPullbackQcoh.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Glue
public import SchemeTheory.ConstructionsOfSchemes.ProjF1Dehomogenization.Universal
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.StructureRestriction
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistChain.MY
public import SchemeTheory.ConstructionsOfSchemes.PullbackTensor.GradedAlgebraPullbackComp
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBaseChangeTwist.SectionIso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjGradedIdeal.NonnegTruncation
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.EventualBijective
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistChartBridge.QuadrupleMorphism
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Chart
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.SymmetricToLaurentEpi
public import SchemeTheory.Descent.EtaleLocal.Characterization
public import SchemeTheory.Descent.EtaleLocal.FinitePresentationLocalAtSource
public import SchemeTheory.Descent.FlatBaseChangeComparison
public import SchemeTheory.Descent.FpqcAffine
public import SchemeTheory.Descent.Modules.FiniteLocallyFreeDescent.Fpqc
public import SchemeTheory.Descent.ProperFpqcLocalAtTarget
public import SchemeTheory.Descent.QuasicoherentAbelian
public import SchemeTheory.Descent.SmoothDescent
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
public import SchemeTheory.Descent.VectorBundleCodimensionOne
public import SchemeTheory.Divisors.Chow.ZeroSchemePullback.ZeroSchemeIdeal
public import SchemeTheory.Divisors.InvertibleQuotient.EpiIso
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TwistedDirectSums
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import SchemeTheory.LimitsOfSchemes.AffineLimitGlobalSections
public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.ModuleSupport
public import SchemeTheory.LimitsOfSchemes.ContractingRationalCurves
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange
public import SchemeTheory.LimitsOfSchemes.FiniteAffineCover
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.Induction
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.MapToFiniteType
public import SchemeTheory.LimitsOfSchemes.GenericPoints
public import SchemeTheory.LimitsOfSchemes.InvertibleUnconditional
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.AlgebraicFlatness
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import SchemeTheory.MoreOnMorphisms.Constructions.ProjAndSpecBaseChange
public import SchemeTheory.MoreOnMorphisms.Constructions.ProjConeChart
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.ChartRestrictScalars
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.Composition
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.FlatBaseChange
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.TorDimensionOpenBase
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.AffinePairDerivedSections
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.StandardOpenSideCondition
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.Composition
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FinitePresentation
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import SchemeTheory.MorphismsOfSchemes.Affine.MorphismRestrictAppTop
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.QuasicoherentPushforward
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.Conormal.ModulePushforwardIso
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.ComparisonSections
public import SchemeTheory.MorphismsOfSchemes.JacobsonPoints.Tfae
public import SchemeTheory.MorphismsOfSchemes.Pullback.StalkCartesian
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.BaseChange
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.Immersion
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.CanonicalSymSurjective
public import SchemeTheory.MorphismsOfSchemes.SectionRatioNoAmple.Pullback
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.StalkMap
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmplePredicateBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.FiberRank.LocallyFree
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationPullbackScheme
public import SchemeTheory.PropertiesOfSchemes.FormalGeometry.CompletionCriteria.OpenExtension
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.GradedSectionsCore
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentDerivedPullbackOpenImmersion
public import SchemeTheory.PropertiesOfSchemes.SectionPowerOverOpen.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.MulSecInjective
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import SchemeTheory.PropertiesOfSchemes.TildeFlat
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.Schemes.Modules.AffineInternalHom
public import SchemeTheory.Schemes.QuasiCoherent.AffineTildeComposition
public import SchemeTheory.Schemes.QuasiCoherent.Coherator.FlatPullback
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification
public import SchemeTheory.TopologiesOnSchemes.InverseImageArrowOpenImmersion
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism

/-!
# The morphism of relative `Proj` for a graded homomorphism bijective in large degrees

Let `ψ : 𝒜 ⟶ ℬ` be a homomorphism of quasi-coherent graded algebras on a scheme `S` that is
an isomorphism in all large degrees. It gives an isomorphism `Proj_S(ℬ) ⟶ Proj_S(𝒜)`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjectiveDeformation.projMapOfEventuallyIso`: this isomorphism.

## Main results

* `DCAG.AlgebraicGeometry.ProjectiveDeformation.chart_comp_projMapOfEventuallyIso`: its restriction
  to the chart over an affine open.

## References

* [Stacks, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks, Tag 07ZJ](https://stacks.math.columbia.edu/tag/07ZJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjMapDomain
open DCAG.AlgebraicGeometry.ProjShared (mapDomain)
open DCAG.AlgebraicGeometry.ProjTwistChain (mapHom)

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveDeformation

section General

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S} (ψ : SheafGradedAlgebraHom A B)
  (hψ : ∀ᶠ d : ℕ in Filter.atTop, IsIso (ψ.app (d : ℤ)))

/-- For `ψ : 𝒜 ⟶ ℬ` an isomorphism in all large degrees, the isomorphism of `Proj_S(ℬ)` with the
open `U(ψ)` on which the morphism to `Proj_S(𝒜)` is defined ([Stacks, Tag 07ZJ], (1)). -/
def projRetract : (relativeProj B).scheme ⟶ ψ.relativeMapDomain.toScheme :=
  (Scheme.topIso _).inv ≫ (((relativeProj B).scheme).isoOfEq
    (relativeMapDomain_eq_top_of_eventually_isIso ψ hψ).symm).hom

/-- The isomorphism of `Proj_S(ℬ)` with `U(ψ)` is a section of the inclusion of `U(ψ)`. -/
theorem projRetract_comp_ι : projRetract ψ hψ ≫ ψ.relativeMapDomain.ι = 𝟙 _ := by
  rw [projRetract, Category.assoc, Scheme.isoOfEq_hom_ι, Scheme.toIso_inv_ι]

/-- The morphism `Proj_S(ℬ) ⟶ Proj_S(𝒜)` induced by a homomorphism `ψ : 𝒜 ⟶ ℬ` that is an
isomorphism in all large degrees ([Stacks, Tag 07ZG]). -/
def projMapOfEventuallyIso : (relativeProj B).scheme ⟶ (relativeProj A).scheme :=
  projRetract ψ hψ ≫ DCAG.AlgebraicGeometry.RelativeProjMap.relativeMapHom ψ

/-- For `ψ : 𝒜 ⟶ ℬ` an isomorphism in all large degrees, `Proj_S(ℬ) ⟶ Proj_S(𝒜)` is an isomorphism
([Stacks, Tag 07ZJ], (2)). -/
instance isIso_projMapOfEventuallyIso : IsIso (projMapOfEventuallyIso ψ hψ) := by
  have := isIso_relativeMapHom_of_eventually_isIso ψ hψ
  rw [projMapOfEventuallyIso, projRetract]
  infer_instance

/-- The morphism `Proj_S(ℬ) ⟶ Proj_S(𝒜)` is one over `S`. -/
theorem projMapOfEventuallyIso_comp_toBase :
    projMapOfEventuallyIso ψ hψ ≫ (relativeProj A).toBase = (relativeProj B).toBase := by
  rw [projMapOfEventuallyIso, Category.assoc,
    DCAG.AlgebraicGeometry.RelativeProjMap.relativeMapHom_comp_toBase, ← Category.assoc,
    projRetract_comp_ι, Category.id_comp]

/-- On the chart over an affine open `V`, the morphism `Proj_S(ℬ) ⟶ Proj_S(𝒜)` is the one of `Proj`
for `Γ(V, 𝒜) ⟶ Γ(V, ℬ)`, followed by the chart of `Proj_S(𝒜)`. -/
theorem chart_comp_projMapOfEventuallyIso (V : S.Opens) (hV : IsAffineOpen V)
    (m : (AlgebraicGeometry.Proj (B.grading V)) ⟶
      (mapDomain (A.grading V) (B.grading V) (ψ.sectionHom V)).toScheme)
    (hm : m ≫ (mapDomain (A.grading V) (B.grading V) (ψ.sectionHom V)).ι = 𝟙 _) :
    (relativeProj B).chart V hV ≫ projMapOfEventuallyIso ψ hψ =
      m ≫ mapHom (A.grading V) (B.grading V) (ψ.sectionHom V) ≫ (relativeProj A).chart V hV := by
  have key := DCAG.AlgebraicGeometry.RelativeProjMap.chart_comp_relativeMapHom ψ ⟨V, hV⟩
  have hfac : (relativeProj B).chart V hV ≫ projRetract ψ hψ =
      m ≫ (((relativeProj B).chart V hV).isoImage
          (mapDomain (A.grading V) (B.grading V) (ψ.sectionHom V))).hom ≫
        (relativeProj B).scheme.homOfLE
          (DCAG.AlgebraicGeometry.RelativeProjMap.chartImage_le ψ ⟨V, hV⟩) := by
    rw [← cancel_mono ψ.relativeMapDomain.ι, Category.assoc, projRetract_comp_ι,
      Category.comp_id, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
      Scheme.Hom.isoImage_hom_ι, ← Category.assoc, hm, Category.id_comp]
  rw [projMapOfEventuallyIso, ← Category.assoc, hfac, Category.assoc, Category.assoc, key]

end General

end DCAG.AlgebraicGeometry.ProjectiveDeformation

end
