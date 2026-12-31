/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DimensionZeroOverField
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Dimension.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.SmoothOverField
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCoveringSet
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartGeneralizations
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiSeparatedVeryReasonable
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeConditionComparisons
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeDecency
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DimensionFunction
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidRestriction.Restrict
import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AffineEtaleCharts
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackComposition
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativelyPerfectCanonical
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SliceGeometricPoints
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.DimensionSemicontinuity
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Normal
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactAffineMorphism
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactQuasiSeparatedOverAffine
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSurjection
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Maps
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.DerivedPullbackData
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Decent.HenselizationOfEquiv
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricDerivedStalk
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdentityNeighborhood
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFinitenessEtaleChart
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleStalk
import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.IdealTorsionFree
import Preliminaries.CohomologyOfSheaves.DerivedPullback.AlongAnIsomorphism
import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
import Preliminaries.CohomologyOfSheaves.DerivedPullback.RestrictionToAnOpen
import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedTensorStalk
import Preliminaries.CohomologyOfSheaves.TorAmplitude.Restriction
import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
import Preliminaries.CohomologyOnSites.KFlat.SiteEquivalenceKFlatTransport
import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
import Preliminaries.CohomologyOnSites.TorAmplitude.Basic
import Preliminaries.CohomologyOnSites.TorAmplitude.Restriction
import Preliminaries.CohomologyOnSites.TorAmplitude.Stalks
import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteBaseChange
import Preliminaries.CommutativeAlgebra.HenselizationUniverse.StrictTensorProduct
import Preliminaries.CommutativeAlgebra.KrullDimension.Module
import Preliminaries.CommutativeAlgebra.Length.Finiteness
import Preliminaries.CommutativeAlgebra.Localization.LocalizedModuleTwoStep
import Preliminaries.DerivedCategories.TotalSingleRowNaturality
import Preliminaries.DifferentialGradedAlgebra.Module.BalancedTensorProduct
import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
import Preliminaries.ModulesOnSites.Sheaf.StalkSemilinearComparison
import Preliminaries.ModulesOnSites.Sheaf.ULiftFiniteColimits
import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
import Preliminaries.MoreOnAlgebra.Dualizing.ExtRegularElement
import Preliminaries.MoreOnAlgebra.ProjResComplexFlat
import Preliminaries.MoreOnAlgebra.RelativelyPerfect.BaseChange
import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsSelfIso
import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTor
import Preliminaries.MoreOnAlgebra.Tor.DerivedRestrictScalarsComp
import Preliminaries.MoreOnAlgebra.TorAmplitude.RingIso
import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
import Preliminaries.SheavesOfModules.StalkRestrictOpenExactness
import Preliminaries.SheavesOfModules.StalkRestrictScalars
import Preliminaries.SitesAndSheaves.Point.LocalizedPoint
import Preliminaries.SitesAndSheaves.Point.OpensConservativeFamily
import Preliminaries.SitesAndSheaves.QuasiCompact.ModuleFilteredColimitSections
import Preliminaries.SitesAndSheaves.SheafSectionEssentiallySmall
import SchemeTheory.ConstructionsOfSchemes.F6Rank128.FiberResidueField
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
import SchemeTheory.ConstructionsOfSchemes.RelativeDifferentialStalk.PullbackMono
import SchemeTheory.Descent.EtaleLocal.Criterion
import SchemeTheory.Descent.EtaleLocal.Properties
import SchemeTheory.Divisors.NormInvertible.Recognition
import SchemeTheory.MoreOnFlatness.EtaleLocalization.TorAmplitudeHenselization
import SchemeTheory.MoreOnFlatness.FlatteningStratification.AffineFlatness
import SchemeTheory.MorphismsOfSchemes.Pullback.StalkCartesian
import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.AffineTensor
import SchemeTheory.Varieties.SmoothOverField.DenseSeparableClosedPoints

/-!
# Relative dimension and the dimensions of the fibres

A morphism $f \colon Y \to X$ of algebraic spaces, locally of finite type, has relative dimension
$\le d$ if and only if all its fibres over spectra of fields have dimension $\le d$.

## Main results

* `DCAG.AlgebraicSpace.hasRelativeDimensionAt_iff_dimensionAtPoint_eq`: over a base with one
  point the relative dimension at a point is the dimension at that point.
* `DCAG.AlgebraicSpace.hasRelativeDimensionLE_iff_forall_dimension_fibre_le`: relative
  dimension $\le d$ in terms of the fibres.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Corollary 1.4 (3), proof.
* [Stacks] The Stacks Project, Tags 03H4, 04N6, 04NH, 04NS and 06LR.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Over a base with one point the relative dimension is the dimension** (Stacks, Tag 04NH, for
the spectrum of a field).  The fibre of a chart is the whole chart, by AxiomMath's
`AlgebraicGeometry.topologicalKrullDimAt_fiber_asFiber_eq_of_subsingleton`. -/
theorem hasRelativeDimensionAt_iff_dimensionAtPoint_eq {X : AlgebraicSpaces B S hS}
    {T : BigFppfOver B S hS} [Subsingleton ((BigFppfOver.toScheme B S hS).obj T)]
    (g : X.1 ⟶ yoneda.obj T) (x : Pts X) (d : ℕ∞) :
    HasRelativeDimensionAt d B S hS g x ↔ dimensionAtPoint B S hS X.1 X.2 x = d := by
  obtain ⟨U, a, ha, p, hp⟩ := exists_etale_chart_at_point B S hS X.1 X.2 x
  have hc : (pointsEquivScheme B S hS U).symm (schemePoint B S hS U p) =
      p.class B S hS (yoneda.obj U) :=
    (pointsEquivScheme B S hS U).symm_apply_eq.2 rfl
  have hx : x = pointsMap B S hS (yoneda.obj U) a
      ((pointsEquivScheme B S hS U).symm (schemePoint B S hS U p)) := by
    rw [hc, hp]
  rw [dimensionAtPoint_eq_of_etale_chart B S hS X.1 X.2 x U a ha p hp, hx,
    hasRelativeDimensionAt_pointsMap_iff B S hS d g U T a (𝟙 (yoneda.obj T))
      (yoneda.preimage (a ≫ g)) ha (etale_presheaf_id_yoneda B S hS T)
      (by rw [yoneda.map_preimage, Category.comp_id]) (schemePoint B S hS U p),
    topologicalKrullDimAt_fiber_asFiber_eq_of_subsingleton]

/-- **Relative dimension and fibres** ([Lan26k, Corollary 1.4 (3), proof]).  A morphism `f` of
algebraic spaces, locally of finite type, has relative dimension at most `d` if and only if its
fibre over every morphism from the spectrum of a field has dimension at most `d`.  The relative
dimension is stable under base change by AxiomMath's
`AlgebraicGeometry.Space.hasRelativeDimensionAt_iff_of_isPullback'` (Stacks, Tag 04NS). -/
theorem hasRelativeDimensionLE_iff_forall_dimension_fibre_le {X Y : AlgebraicSpaces B S hS}
    {f : Y ⟶ X} (hf : IsLocallyOfFiniteType B S hS f.hom) (d : ℕ) :
    HasRelativeDimensionLE d B S hS f.hom ↔ ∀ s : Representative X,
      dimension B S hS (pullback f s.hom).1 (pullback f s.hom).2 ≤ d := by
  have hT (s : Representative X) :
      Subsingleton ((BigFppfOver.toScheme B S hS).obj (s.siteObject B S hS X.1)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum s.carrier))
  have sq (s : Representative X) : IsPullback (pullback.snd f s.hom).hom (pullback.fst f s.hom).hom
      s.hom.hom f.hom :=
    ((IsPullback.of_hasPullback f s.hom).map (ObjectProperty.ι _)).flip
  have key (s : Representative X) (y : Pts (pullback f s.hom)) (e : ℕ∞) :
      dimensionAtPoint B S hS (pullback f s.hom).1 (pullback f s.hom).2 y = e ↔
        HasRelativeDimensionAt e B S hS f.hom (ptsMap (pullback.fst f s.hom) y) := by
    rw [← hasRelativeDimensionAt_iff_dimensionAtPoint_eq (pullback.snd f s.hom).hom y e]
    exact hasRelativeDimensionAt_iff_of_isPullback' B S hS e (sq s) Y.2 X.2 s.space.2 hf y
  refine ⟨fun h s ↦ iSup_le fun y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨e, he, hy⟩ := h (ptsMap (pullback.fst f s.hom) y)
    rw [(key s y e).2 hy]
    exact_mod_cast he
  · obtain ⟨s, hs⟩ : ∃ s : Representative X, s.point = ptsMap f y := Quot.exists_rep _
    let t : Pts s.space :=
      (pointsEquivScheme B S hS (s.siteObject B S hS X.1)).symm (⊥ : PrimeSpectrum s.carrier)
    obtain ⟨y', -, rfl⟩ := exists_points_of_isPullback B S hS (sq s) t y
      ((BaseChange.ptsMap_hom_eq s t).trans hs)
    have hle :=
      (le_iSup (dimensionAtPoint B S hS (pullback f s.hom).1 (pullback f s.hom).2) y').trans (h s)
    obtain ⟨e, he⟩ : ∃ e : ℕ, dimensionAtPoint B S hS _ (pullback f s.hom).2 y' = (e : ℕ∞) := by
      have h0 := zero_le_dimensionAtPoint B S hS (pullback f s.hom).2 y'
      generalize dimensionAtPoint B S hS _ (pullback f s.hom).2 y' = a at h0 hle
      induction a with
      | bot => simp at h0
      | coe a => exact ⟨a.toNat, congrArg _ (ENat.natCast_toNat
          (ne_top_of_le_ne_top (ENat.natCast_ne_top d) (WithBot.coe_le_coe.1 hle))).symm⟩
    exact ⟨e, by rw [he] at hle; exact_mod_cast hle, (key s y' e).1 he⟩

end DCAG.AlgebraicSpace
