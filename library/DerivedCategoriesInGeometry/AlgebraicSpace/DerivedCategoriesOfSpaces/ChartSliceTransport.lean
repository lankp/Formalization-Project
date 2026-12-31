/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PseudoCoherent/ChartSliceTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleSliceComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.PerfectnessLocalOnSmallEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.Perfect.SiteEquivalenceTransport
public import Preliminaries.CohomologyOnSites.PseudoCoherent.DistinguishedTriangles
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Modules on the slice at an étale chart

Let `U` be an étale chart of an algebraic space `X`.  The slice `X_étale/U` of the small étale site
is that of the algebraic space `h_U`, and the restriction of an `𝒪_X`-module to the slice is its
étale restriction along `h_U ⟶ X`.

## Main definitions

* `AlgebraicGeometry.Space.chartSliceReindexOverIso`

## References

* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- The restriction of an `𝒪_X`-module to the slice at a chart `U`, as a module on the small étale
site of `h_U`, is its étale restriction along `h_U ⟶ X`. -/
def chartSliceReindexOverIso (U : SmallEtale B S hS X.1) :
    SheafOfModules.overFunctor (structureRingSheaf B S hS X) U ⋙
        chartModuleSliceReindex B S hS X U ≅
      etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
        (isEtale_chartToSpace B S hS X U) :=
  NatIso.ofComponents
    (fun M ↦ (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by intro A A' a; ext x; rfl)))
    (fun f ↦ by ext; rfl)

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] RingedSite.iterHasSheafifyAll RingedSite.iterWEqAll
  RingedSite.sliceRestrictionPreservesFiniteLimits
  RingedSite.sliceRestrictionPreservesFiniteColimits
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits

/-- The equivalence from modules on the chart to modules on the slice is additive. -/
instance chartModuleSliceEquiv_inverse_additive (U : SmallEtale B S hS X.1) :
    (chartModuleSliceEquiv B S hS X U).inverse.Additive where
  map_add := by intros; ext; rfl

/-- Étale restriction to a chart is additive. -/
instance etaleModulePullback_chartToSpace_additive (U : SmallEtale B S hS X.1) :
    (etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
      (isEtale_chartToSpace B S hS X U)).Additive :=
  etaleModulePullback_additive B S hS (chartToSpace B S hS X U) (isEtale_chartToSpace B S hS X U)

/-- Étale restriction to a chart is left exact. -/
instance preservesFiniteLimits_etaleModulePullback_chartToSpace (U : SmallEtale B S hS X.1) :
    PreservesFiniteLimits (etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
      (isEtale_chartToSpace B S hS X U)) :=
  preservesFiniteLimits_etaleModulePullback B S hS (chartToSpace B S hS X U)
    (isEtale_chartToSpace B S hS X U)

/-- Étale restriction to a chart is right exact. -/
instance preservesFiniteColimits_etaleModulePullback_chartToSpace (U : SmallEtale B S hS X.1) :
    PreservesFiniteColimits (etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
      (isEtale_chartToSpace B S hS X U)) :=
  preservesFiniteColimits_etaleModulePullback B S hS (chartToSpace B S hS X U)
    (isEtale_chartToSpace B S hS X U)

/-- The étale restriction to a chart, given as an object of the ringed site, is additive. -/
instance etaleModulePullback_chartToSpace_additive' (U : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    (etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
      (isEtale_chartToSpace B S hS X U)).Additive :=
  etaleModulePullback_additive B S hS (chartToSpace B S hS X U) (isEtale_chartToSpace B S hS X U)

/-- The étale restriction to a chart, given as an object of the ringed site, is left exact. -/
instance preservesFiniteLimits_etaleModulePullback_chartToSpace'
    (U : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    PreservesFiniteLimits (etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
      (isEtale_chartToSpace B S hS X U)) :=
  preservesFiniteLimits_etaleModulePullback B S hS (chartToSpace B S hS X U)
    (isEtale_chartToSpace B S hS X U)

/-- The étale restriction to a chart, given as an object of the ringed site, is right exact. -/
instance preservesFiniteColimits_etaleModulePullback_chartToSpace'
    (U : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    PreservesFiniteColimits (etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
      (isEtale_chartToSpace B S hS X U)) :=
  preservesFiniteColimits_etaleModulePullback B S hS (chartToSpace B S hS X U)
    (isEtale_chartToSpace B S hS X U)

/-- The `𝒪_X`-modules on a slice of the small étale site form an abelian category. -/
local instance (priority := high) modules_over_abelian'
    (U : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    Abelian (SheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over U)) :=
  SheafOfModules.instAbelian _

/-- The modules on the localized ringed site at a chart form an abelian category. -/
local instance (priority := high) modules_ringedSiteOver_abelian
    (U : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    Abelian (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf ((smallEtaleRingedSite B S hS X.1 X.2).over U).O)) :=
  SheafOfModules.instAbelian _

end AlgebraicGeometry.Space
