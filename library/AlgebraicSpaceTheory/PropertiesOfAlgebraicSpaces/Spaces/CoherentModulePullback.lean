/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentModulePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubsetBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sites.Topos.AbelianPushforwardExact
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFiniteType
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# The pullback of a coherent module to a locally Noetherian space is coherent

## Main results

* `AlgebraicGeometry.Space.isCoherent_modulePullback`: for a morphism `f : X ⟶ Y` with `X` locally
  Noetherian, the pullback of a coherent `𝒪_Y`-module is coherent.

## References

* [Stacks Project, Tag 07UB](https://stacks.math.columbia.edu/tag/07UB)
* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- For a morphism `f : X ⟶ Y` of algebraic spaces with `X` locally Noetherian, the pullback of a
coherent `𝒪_Y`-module is a coherent `𝒪_X`-module. -/
theorem isCoherent_modulePullback
    [Fact (HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    (f : X ⟶ Y) (G : Modules.{u, u} B S hS Y.1 Y.2) (hG : IsCoherent B S hS Y.1 Y.2 G) :
    IsCoherent B S hS X.1 X.2 ((modulePullback B S hS f).obj G) := by
  have hcoh : SheafOfModules.IsCoherentOnSite G := hG.toIsCoherentOnSite
  have hft : SheafOfModules.IsFiniteTypeOnSite G :=
    isFiniteTypeOnSite_of_isCoherentOnSite B S hS Y G
  refine (isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS X.1 X.2
    ((modulePullback B S hS f).obj G)).2 ⟨?_, ?_⟩
  · exact isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS f G
      hG.toIsQuasicoherentOnSite
  · exact DCAG.SheafOfModules.presheaf_isFiniteType_of_isFiniteTypeOnSite _
      (isFiniteTypeOnSite_modulePullback B S hS f G hft)

/-- The statement of `isCoherent_modulePullback` as an instance. -/
instance isCoherent_modulePullback_instance
    [Fact (HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    (f : X ⟶ Y) (G : Modules.{u, u} B S hS Y.1 Y.2) [hG : IsCoherent B S hS Y.1 Y.2 G] :
    IsCoherent B S hS X.1 X.2 ((modulePullback B S hS f).obj G) :=
  isCoherent_modulePullback B S hS f G hG

/-- The statement of `isCoherent_modulePullback` with the locally Noetherian condition as an
explicit hypothesis. -/
theorem isCoherent_modulePullback_of_hasEtaleLocalProperty (f : X ⟶ Y)
    (hLN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (G : Modules.{u, u} B S hS Y.1 Y.2) (hG : IsCoherent B S hS Y.1 Y.2 G) :
    IsCoherent B S hS X.1 X.2 ((modulePullback B S hS f).obj G) :=
  have : Fact (HasEtaleLocalProperty B S hS X.1
      (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨hLN⟩
  isCoherent_modulePullback B S hS f G hG

end AlgebraicGeometry.Space
