/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PseudoCoherent/ChartSliceTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleSliceComparison
public import Preliminaries.CohomologyOnSites.Perfect.SiteEquivalenceTransport
public import Preliminaries.CohomologyOnSites.PseudoCoherent.DistinguishedTriangles
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import SchemeTheory.EtaleCohomology.FppfEtaleComparison.ModuleHigherVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineBaseChangeChart
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartCohomologyVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.PerfectnessLocalOnSmallEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules

/-!
# Pseudo-coherence and perfectness from an étale scheme chart to the slice at that chart

Let `X` be an algebraic space and `U` an étale scheme chart of `X`.  The small étale site of the
algebraic space `h_U` represented by the chart is the slice `X_étale/U` (Stacks 04M0,
`AlgebraicGeometry.Space.SmallEtale.chartLocalizationEquivalence`), with the structure sheaves
agreeing.  Under that equivalence the restriction of an object `E` of `D(𝒪_X)` to the slice is
the étale restriction `E|_U` of Equation 03LW along the structure morphism of the chart.  This
file records that `m`-pseudo-coherence (Stacks 08FT) and perfectness (Stacks 08G5) of `E|_U` on
the small étale site of `h_U` give the same property of the restriction of `E` to the slice.

## References

* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- The restriction of an `𝒪_X`-module to the slice at a chart, read on the small étale site of
the chart through the comparison of Stacks 04M0, is its étale restriction along the structure
morphism of the chart.  Both have the sections of the module over the composite chart. -/
def chartSliceReindexOverIso (U : SmallEtale B S hS X.1) :
    SheafOfModules.overFunctor (structureRingSheaf B S hS X) U ⋙
        chartModuleSliceReindex B S hS X U ≅
      etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
        (isEtale_chartToSpace B S hS X U) :=
  NatIso.ofComponents
    (fun M => (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk (fun _ => Iso.refl _) (by intro A A' a; ext x; rfl)))
    (fun f => by ext; rfl)

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] RingedSite.sliceHasSheafify RingedSite.sliceWEqualsLocallyBijective
  RingedSite.iterHasSheafifyAll RingedSite.iterWEqAll
  RingedSite.sliceRestrictionPreservesFiniteLimits
  RingedSite.sliceRestrictionPreservesFiniteColimits
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits

/-- The transport of modules from the small étale site of a chart back to the slice is
additive. -/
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

/-- Étale restriction to a chart is additive, for a chart spelled as an object of the ringed
site. -/
instance etaleModulePullback_chartToSpace_additive' (U : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    (etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
      (isEtale_chartToSpace B S hS X U)).Additive :=
  etaleModulePullback_additive B S hS (chartToSpace B S hS X U) (isEtale_chartToSpace B S hS X U)

/-- Étale restriction to a chart is left exact, for a chart spelled as an object of the ringed
site. -/
instance preservesFiniteLimits_etaleModulePullback_chartToSpace'
    (U : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    PreservesFiniteLimits (etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
      (isEtale_chartToSpace B S hS X U)) :=
  preservesFiniteLimits_etaleModulePullback B S hS (chartToSpace B S hS X U)
    (isEtale_chartToSpace B S hS X U)

/-- Étale restriction to a chart is right exact, for a chart spelled as an object of the ringed
site. -/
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

/-- The `𝒪_X`-modules on a slice of the small étale site, in the spelling of the localized ringed
site, form an abelian category. -/
local instance (priority := high) modules_ringedSiteOver_abelian
    (U : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    Abelian (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf ((smallEtaleRingedSite B S hS X.1 X.2).over U).O)) :=
  SheafOfModules.instAbelian _

end AlgebraicGeometry.Space

end
