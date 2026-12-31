/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Stacks.InvertibleCoherent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartGeneralizations
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeDecency
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreInducing
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonablePermanence
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.ChartCoversTop
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Divisors.MorphismWeaklyAssociated.SpaceEtalePullback
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartRestrictionFromSite
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ClosedSubsetsOfProperSpaces
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.QuasiFiniteAtComposition
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.SpecStalkInSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.CompositeChartData
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationCancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleEtaleChartTransport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePullbackSupportEquality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactAffineMorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionToOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleTargetModuleFMapRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteLocallyFreeChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkInvertible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleModuleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffinePushforwardQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafGeometricStalk
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
public import Preliminaries.ModulesOnSites.Sites.Cohomology.DerivedPushforward.PullbackAdjunction
public import Preliminaries.ModulesOnSites.Spaces.FiniteLocallyFreeSiteComparison
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCoveringFpqc
public import SchemeTheory.Descent.Germ.TranscendenceDegreeFinite
public import SchemeTheory.Descent.Modules.FiniteLocallyFreeDescent.Fpqc
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffective
public import SchemeTheory.Divisors.RelativeWeakAssassin.FinitePushforward
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullback
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.ContainmentConstructible
public import SchemeTheory.MorphismsOfSchemes.Flat.FibrewisePoint
public import SchemeTheory.PicardSchemesOfCurves.Group
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Maps
import SchemeTheory.Descent.EtaleLocal.Criterion
import SchemeTheory.Descent.EtaleLocal.Properties

/-!
# Spectra of local rings of an algebraic space

The morphisms from the spectra of the local rings of a chart to the algebraic space are flat, and
the closed point goes to the given point.

## Main definitions

* `AlgebraicSpace.fromSpecStalkHom`: for a morphism `a : U ⟶ Y` from a scheme and a point `u` of
  `U`, the composite $\operatorname{Spec}(\mathcal{O}_{U,u}) \to U \to Y$.

## Main results

* `AlgebraicSpace.isFlat_stalkHom`: the morphism `l_p : Spec 𝒪_{T,p} ⟶ T` is flat.
* `AlgebraicSpace.isFlatHom_fromSpecStalkHom`: the morphism $\operatorname{Spec}(\mathcal{O}_{U,u})
  \to Y$ is flat for `a` étale.
* `AlgebraicSpace.ptsMap_fromSpecStalkHom_closedPoint`: the closed point of
  $\operatorname{Spec}(\mathcal{O}_{U,u})$ lies above the image of `u`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry (yonedaSpace)
open AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace DCAG.AlgebraicSpace

/-- The morphism `l_p : Spec 𝒪_{T,p} ⟶ T` is flat. -/
theorem isFlat_stalkHom (T : BigFppfOver B S hS) (p : (BigFppfOver.toScheme B S hS).obj T) :
    IsFlat B S hS (stalkHom T p).hom :=
  (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
    AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget _).2 (flat_fromSpecStalk _ p)

section

variable {Y : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS} (a : yonedaSpace B S hS U ⟶ Y)
    (u : (BigFppfOver.toScheme B S hS).obj U)

/-- For a morphism `a : U ⟶ Y` from a scheme and a point `u` of `U`, the composite
$\operatorname{Spec}(\mathcal{O}_{U,u}) \to U \to Y$. -/
def fromSpecStalkHom : yonedaSpace B S hS (BigFppfOver.specStalk B S hS U u) ⟶ Y :=
  (ObjectProperty.homMk (yoneda.map (BigFppfOver.specStalkTo B S hS U u)) :
    _ ⟶ yonedaSpace B S hS U) ≫ a

variable {a u}
variable (ha : Space.IsEtale B S hS a.hom) {y : Pts Y} (hu : ChartPoint B S hS U a.hom u y)

include ha in
/-- The morphism $\operatorname{Spec}(\mathcal{O}_{U,u}) \to Y$ is flat for `a` étale. -/
theorem isFlatHom_fromSpecStalkHom : IsFlatHom (fromSpecStalkHom a u) := by
  refine isFlat_comp B S hS (yonedaSpace B S hS _).2 (yonedaSpace B S hS U).2 Y.2 _ _
    (isFlat_yoneda_map B S hS _ ?_) (isFlat_of_isEtale B S hS ha)
  rw [BigFppfOver.toScheme_map_specStalkTo]
  exact flat_fromSpecStalk _ u

include hu in
/-- The closed point of $\operatorname{Spec}(\mathcal{O}_{U,u})$ lies above the image of `u`. -/
theorem ptsMap_fromSpecStalkHom_closedPoint :
    ptsMap (fromSpecStalkHom a u) (BigFppfOver.specStalkClosedPoint B S hS U u) = y := by
  refine (pointsMap_comp_apply B S hS _ a.hom _).trans ?_
  rw [← ptsMap_symm_eq_of_chartPoint hu]
  exact congrArg (ptsMap a) ((pointsEquivScheme B S hS U).eq_symm_apply.2
    (BigFppfOver.pointsToScheme_pointsMap_specStalkTo B S hS U u))

end

end DCAG.AlgebraicSpace
