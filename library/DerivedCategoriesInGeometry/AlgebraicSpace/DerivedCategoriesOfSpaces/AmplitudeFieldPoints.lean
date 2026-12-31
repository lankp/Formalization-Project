/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PseudoCoherent/AmplitudeFieldPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveStepOne
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.SmoothOverField
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageUniformBound
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperRepresentableDirectImageCoherence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartGeneralizations
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeDecency
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AffineEtaleCharts
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativelyPerfectCanonical
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedModules
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SliceGeometricPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.DimensionSemicontinuity
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Normal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactAffineMorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactQuasiSeparatedOverAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteDirectImageChartFiniteness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricDerivedStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteContainsSpec
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineChartModelBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedFibreBettiNumbers
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleStructureSheafPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorIndependenceSchemeComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapConstruction
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.CohomologyOnSites.TorAmplitude.Basic
public import Preliminaries.CohomologyOnSites.TorAmplitude.Restriction
public import Preliminaries.DerivedCategories.DerivedCategory.StandardModelScoped
public import Preliminaries.DerivedCategories.PseudoCoherentNakayama
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
public import Preliminaries.ModulesOnSites.Sheaf.StalkSemilinearComparison
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsSelfIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedRestrictScalarsComp
public import Preliminaries.MoreOnAlgebra.TorAmplitude.RingIso
public import Preliminaries.SitesAndSheaves.Point.LocalizedPoint
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.Descent.Etale.FpqcDescentApplication.OpenImmersion
public import SchemeTheory.Descent.EtaleLocal.Criterion
public import SchemeTheory.Descent.EtaleLocal.Properties
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.TorAmplitudeHenselization
public import SchemeTheory.MoreOnFlatness.FlatteningStratification.AffineFlatness
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.Schemes.IdealSheafComapMul
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical
public import SchemeTheory.Varieties.SmoothOverField.DenseSeparableClosedPoints

/-!
# The cohomological amplitude of a pseudo-coherent complex is detected at field points

Let `Y` be a quasi-compact algebraic space and `E ∈ D(𝒪_Y)` pseudo-coherent. If the derived
fibre `Ly^*E` lies in `D^{≤ a}` at every field-valued point `y : Spec k ⟶ Y`, then `E` lies in
`D^{≤ a}`. This is the derived Nakayama lemma (Stacks 068V) for algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.isZero_homology_of_isZero_homology_chartModel`: `ε^*((-)~)` reflects
  vanishing of cohomology.

## References

* [Stacks Project, Tag 068V](https://stacks.math.columbia.edu/tag/068V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

open scoped DCAG.StandardDerivedModel

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section ChartModel

private theorem isQuasicoherent_tilde_functor_obj (R : CommRingCat.{u}) (M : ModuleCat.{u} R) :
    ((tilde.functor R).obj M).IsQuasicoherent :=
  inferInstance

private theorem isZero_tilde_functor_obj_iff (R : CommRingCat.{u}) (M : ModuleCat.{u} R) :
    IsZero ((tilde.functor R).obj M) ↔ IsZero M :=
  ⟨fun h ↦ IsZero.of_full_of_faithful_of_isZero (tilde.functor R) _ h,
    fun h ↦ Functor.map_isZero _ h⟩

variable {A : Type u} [CommRing A] (hA : B.Contains (Spec (CommRingCat.of A)))
  (g : B.obj hA ⟶ B.obj hS)

/-- The cohomology of the chart model `ε^*(P~)` is `ε^*` of the sheaf associated with the
cohomology of `P`. -/
def homologyChartModelIso (P : CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ) :
    (DerivedCategory.homologyFunctor _ i).obj
      ((representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).obj
        ((tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.restrictFunctor
          (Iso.refl ((BigFppfOver.toScheme B S hS).obj
            (specFppfOver B S hS hA g))).hom).mapDerivedCategory.obj (DerivedCategory.Q.obj P))) ≅
      (representedAssociatedModule B S hS (specFppfOver B S hS hA g)
        (isAlgebraicSpace_yoneda B S hS _)).obj
        ((tilde.functor (CommRingCat.of A)).obj (P.homology i)) :=
  haveI := AlgebraicGeometry.tilde.preservesFiniteLimits (CommRingCat.of A)
  let G := representedAssociatedModule B S hS (specFppfOver B S hS hA g)
    (isAlgebraicSpace_yoneda B S hS _)
  let eX := chartModelTildeIso B S hS hA g P ≪≫
    ((tilde.functor (CommRingCat.of A)).mapDerivedCategoryFactors.app P).symm
  (DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso G i).app _ ≪≫
    G.mapIso ((DerivedCategory.homologyFunctor _ i).mapIso eX ≪≫
      (DCAG.DerivedCategoryHomology.mapDerivedCategoryHomologyIso
        (tilde.functor (CommRingCat.of A)) i).app _ ≪≫
      (tilde.functor (CommRingCat.of A)).mapIso
        ((DerivedCategory.homologyFunctorFactors _ i).app P))

/-- **`ε^*((-)~)` reflects vanishing of cohomology.** If the `i`-th cohomology sheaf of the chart
model `ε^*(P~)` on `h_{Spec A}` vanishes, then `H^i(P) = 0`. -/
theorem isZero_homology_of_isZero_homology_chartModel (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (i : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).obj
        ((tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.restrictFunctor
          (Iso.refl ((BigFppfOver.toScheme B S hS).obj
            (specFppfOver B S hS hA g))).hom).mapDerivedCategory.obj (DerivedCategory.Q.obj P))))) :
    IsZero (P.homology i) :=
  (isZero_tilde_functor_obj_iff _ _).1 <|
    have := isQuasicoherent_tilde_functor_obj (.of A) (P.homology i)
    (isZero_representedAssociatedModule_iff B S hS (specFppfOver B S hS hA g)
      ((tilde.functor (.of A)).obj (P.homology i))).1
      (h.of_iso (homologyChartModelIso hA g P i).symm)

end ChartModel

end AlgebraicGeometry.Space

end
