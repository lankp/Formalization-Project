/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartRestrictionCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeSpaceMapComp
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import SchemeTheory.Descent.Germs.FiberDimension
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisor
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.IdealZeroLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.SiteConverse
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionQuasicoherent

/-!
# Two constructions of the restriction of a module to a chart

Let `M` be a quasi-coherent module on an algebraic space `X` over `S` and let `A` be an étale chart
of `X`. The module `restrictToChart` on the scheme of `A` has the sections of `M` over the opens of
`A`, sheafified. The module `chartSchemeModule` comes from two equivalences: the slice of the small
étale site of `X` at `A` is the small étale site of `A`
(`AlgebraicGeometry.Space.SmallEtale.chartLocalizationEquivalence`), and the quasi-coherent modules
on that site are those on the scheme of `A` ([Stacks, Tag 03DX]). The two are isomorphic.

## Main definitions

* `AlgebraicGeometry.Space.restrictToChartSchemeIsoChartSchemeModule`: the isomorphism before
  sheafification.
* `AlgebraicGeometry.Space.restrictToChartIsoChartSchemeModule`: the isomorphism.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 056L](https://stacks.math.columbia.edu/tag/056L)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- For a quasi-coherent `𝒪_X`-module `M` the module `restrictToChartScheme` on the scheme of an
étale chart is isomorphic to `chartSchemeModule`. -/
noncomputable def restrictToChartSchemeIsoChartSchemeModule
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X)) (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    restrictToChartScheme B S hS X.1 X.2 M A ≅ chartSchemeModule B S hS X M hM A :=
  restrictToChartSchemeIsoChartComparison B S hS X M A ≪≫
    eqToIso (restrictModule_chartSchemeEtaleModule_eq_pushforward B S hS X M hM A).symm ≪≫
      (chartSchemeModuleIsoRestrictModule B S hS X M hM A).symm

/-- For a quasi-coherent `𝒪_X`-module `M` the module `restrictToChart` on the scheme of an étale
chart is isomorphic to `chartSchemeModule`. -/
noncomputable def restrictToChartIsoChartSchemeModule
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X)) (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    restrictToChart B S hS X.2 M A ≅ chartSchemeModule B S hS X M hM A :=
  restrictToChartIsoRestrictToChartScheme B S hS X.2 M A ≪≫
    restrictToChartSchemeIsoChartSchemeModule B S hS X M hM A

end AlgebraicGeometry.Space
