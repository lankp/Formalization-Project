/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjPoint/FunctorialityClosedImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.EventualBijective
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjFunctoriality
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtalePresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartPushBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ConstructiblePoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeAdjunction
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.LeftQuasiInverse
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.UnitIdeal
public import Mathlib
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingCategory.GlueingDatum
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingCategory.Adjunction
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Basic
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Exact
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Modules
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.BaseChange
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.MainTheorem
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import SchemeTheory.ConstructionsOfSchemes.GluedTwistAlgebra.Assemble
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBaseChangeTwist.Iso
public import SchemeTheory.ConstructionsOfSchemes.Morphism.TwistAlgebra
public import SchemeTheory.ConstructionsOfSchemes.RelativeTwistRigidity.Basic
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.RelativeProj
public import Preliminaries.SheavesOnSpaces.ChartTransNonNested.Glue
public import SchemeTheory.ConstructionsOfSchemes.TwistUnique.Basic
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.LimitsOfSchemes.LocalDescentGlue
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.TwistSectionOn
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaRestrictionSections
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistQcoh.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBaseChangeTwist.SectionIso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineTensorGeneral
public import Preliminaries.ModulesOnSites.Sheaf.LaurentAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerMultiplication
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.Algebra
public import SchemeTheory.ConstructionsOfSchemes.ProjMapCard.Multiplication
public import SchemeTheory.ConstructionsOfSchemes.TwistDataConstruction.Absolute
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraFunctoriality
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDegreeZeroIso
public import Preliminaries.ModulesOnSites.Sheaf.PullbackGradedAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerInteger
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentPullback
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import Mathlib.CategoryTheory.Category.Basic
public import Preliminaries.SheavesOfModules.TensorPowerAssoc.Integer
public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleUnique
public import Preliminaries.SheavesOfModules.NonvanishingTrivialize.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionMonoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualBijective
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Converse
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Preliminaries.ModulesOnSites.Sheaf.TwistActionMorphism
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Comparison
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Chart
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.GradedSectionsCore
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import SchemeTheory.Divisors.RelativeProj
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Nested
public import SchemeTheory.ConstructionsOfSchemes.ProjPolynomialSections.GradedIso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualSurjective
public import SchemeTheory.MoreOnMorphisms.Constructions.ProjAndSpecBaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.Descent.RelativeGluingOverBasis
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.LimitsOfSchemes.HomGlue
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import Preliminaries.ModulesOnSites.Sheaf.TensorAssociatorSections
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.ComparisonSections
public import SchemeTheory.Schemes.PullbackSections.Affine
public import Preliminaries.ModulesOnSites.ExtendScalarsBaseRing
public import Preliminaries.ModulesOnSites.RelativeProjTwists.RingedSite
public import SchemeTheory.ConstructionsOfSchemes.PullbackTensor.GradedAlgebraPullbackComp
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProj
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushPull
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedForgetColimits
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraMonoidalAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackMonoidalSheaf
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule
public import Mathlib.CategoryTheory.GradedObject
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Monad.Comonadicity
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedForgetRightAdjoint
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.CategoryTheory.Center.Linear
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Preliminaries.DifferentialGradedAlgebra.DGCategory
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.RestrictPullbackBridge
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.Statement
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.ConstructionsOfSchemes.MorphismsIntoProj
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOneRepresents
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartDegreeOpenEquiv
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.DegreeOpenCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPointsAlgebraicSpace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence
public import SchemeTheory.Descent.QuasiCoherent.DescentData
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Preliminaries.ModulesOnSites.Sites.OverMapComp
public import SchemeTheory.Descent.QuasiCoherent.SigmaSummands
public import SchemeTheory.Descent.AssociatedModule.NatIsoSquare
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffectiveUnconditional
public import SchemeTheory.Descent.QuasiCoherent.ZariskiTransitionExists
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Preliminaries.Stacks.Sites.Descent.OfRefinement
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FullnessViaSigmaSite
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberPerMemberIsoDirect
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FamilyPullback
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModulePullbackSquare
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.HomDescent
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringComposition
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePullbackSupportEquality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackFlatDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackFlatExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePullbackFlatReflection
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteDatumSheaf
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.SingleMorphismHomDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FormallySmooth.EtaleCovering
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCounit
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FpqcChartFullness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiModulePullback
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcSourceLocalityTransfer
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.Canonical
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.RepresentedZariskiModuleBase
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.HomPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelativeProjPoint.ZariskiReadingAdjunction

/-!
# Maps of graded algebras surjective in high degree, on the canonical relative Proj

In Situation 0849 let `ψ : 𝒜₁ ⟶ 𝒜₂` be a map of quasi-coherent graded `𝒪_X`-algebras on an
algebraic space `X` such that `ψ_d : 𝒜₁,d ⟶ 𝒜₂,d` is surjective for `d ≫ 0`, surjectivity of a
map of sheaves of modules on the small étale site being local surjectivity. Then every
restriction `f^*ψ` of `ψ` to a scheme point `f : T ⟶ X` is an epimorphism in the same degrees, so
the results of `StacksFrontier.AlgebraicGeometry.Spaces.RelativeProjFunctorialityClosedImmersion`
apply to `ψ` itself: `U(ψ) = Proj_X(𝒜₂)` and `r_ψ : U(ψ) ⟶ Proj_X(𝒜₁)` is a closed immersion of
algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.epi_map_of_isIso_counit`: a right adjoint between abelian categories
  carries an epimorphism between objects at which the counit is invertible to an epimorphism, as
  soon as the unit is invertible on a class of objects closed under cokernels and containing the
  images of those objects.
* `AlgebraicGeometry.Space.epi_zariskiReading_map`: the Zariski reading of quasi-coherent modules
  on a represented algebraic space preserves epimorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Filter
open DCAG.AlgebraicGeometry.RelativeProjMapDomain

attribute [local instance 5000] SheafOfModules.instAbelian

universe u m

namespace AlgebraicGeometry.Space

universe u₁ v₁ u₂ v₂

/-- **A right adjoint preserves an epimorphism between objects at which the counit is
invertible**, provided the unit is invertible on a class of objects which contains the images
of the two objects and is closed under cokernels: the cokernel of the image of the epimorphism
lies in that class, and its image under the left adjoint is the cokernel of an epimorphism. -/
theorem epi_map_of_isIso_counit {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [Abelian C] [Abelian D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (P : ObjectProperty C)
    (hP : ∀ {Y₁ Y₂ : C} (φ : Y₁ ⟶ Y₂), P Y₁ → P Y₂ → P (cokernel φ))
    (hunit : ∀ Y, P Y → IsIso (adj.unit.app Y)) {N₁ N₂ : D} (g : N₁ ⟶ N₂) (hg : Epi g)
    (hε₁ : IsIso (adj.counit.app N₁)) (hε₂ : IsIso (adj.counit.app N₂)) (h₁ : P (R.obj N₁))
    (h₂ : P (R.obj N₂)) : Epi (R.map g) := by
  have := adj.isLeftAdjoint
  have := adj.isRightAdjoint
  have := hunit _ (hP (R.map g) h₁ h₂)
  have hLg : L.map (R.map g) = adj.counit.app N₁ ≫ g ≫ inv (adj.counit.app N₂) := by
    rw [← cancel_mono (adj.counit.app N₂), Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
    exact adj.counit.naturality g
  have : Epi (L.map (R.map g)) := by rw [hLg]; infer_instance
  have hz : IsZero (L.obj (cokernel (R.map g))) :=
    (isZero_cokernel_of_epi (L.map (R.map g))).of_iso (PreservesCokernel.iso L (R.map g))
  exact Preadditive.epi_of_isZero_cokernel _
    ((R.map_isZero hz).of_iso (asIso (adj.unit.app (cokernel (R.map g)))))

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The Zariski reading preserves epimorphisms of quasi-coherent modules.** For an epimorphism
`g` of quasi-coherent `𝒪`-modules on the small étale site of a represented algebraic space
`yoneda.obj T`, the induced map on the Zariski opens of the scheme of `T` is an epimorphism of
`𝒪_T`-modules. -/
theorem epi_zariskiReading_map (T : BigFppfOver B S hS)
    {N₁ N₂ : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)}
    (g : N₁ ⟶ N₂) (hg : Epi g) (h₁ : N₁.IsQuasicoherentOnSite) (h₂ : N₂.IsQuasicoherentOnSite) :
    Epi ((SheafOfModules.pushforward.{u} (selfOpensStructureMap B S hS T)).map g) :=
  epi_map_of_isIso_counit (zariskiReadingAdjunction T)
    (SheafOfModules.isQuasicoherent _)
    (fun φ h₁ h₂ => @DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel
      _ _ _ φ h₁ h₂)
    (fun Y hY => isIso_zariskiReadingAdjunction_unit_app T Y hY) g hg
    (isIso_zariskiReadingAdjunction_counit_app T N₁ h₁)
    (isIso_zariskiReadingAdjunction_counit_app T N₂ h₂)
    (isQuasicoherent_zariskiReading_piece T N₁ h₁) (isQuasicoherent_zariskiReading_piece T N₂ h₂)

end AlgebraicGeometry.Space

end
