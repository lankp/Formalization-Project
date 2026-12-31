/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RelativeBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductPullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.FlatRelationQuotient
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.PreimagePointSet
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.TranscendenceDegreeBound
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartRestrictionFromSite
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatnessOnChartDiagrams
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.SurjectiveChartDiagram
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Flatness.Flattening.LimitPreserving
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ChartsOverCovering
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativeStalks
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativelyPerfectCanonical
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SliceGeometricPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.InverseImageRingedSiteInstances
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartRespectsIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ModuleSupportProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationCancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ModulePullbackFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineDerivedPushforwardOfComplex
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Chow.IntegralClosedSubspaceMaps
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedPullbackGeometricStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartOfIsEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.PseudoCoherentPullbackRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperFlatSingleDegreeRankLocus
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleStructureSheafPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SpaceDerivedCategory
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.RelativeTorAmplitudeAffine
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.RestrictionToAnOpen
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOnSites.Sites.Point.ModuleStalkOverTorAmplitude
public import Preliminaries.CohomologyOnSites.TorAmplitude.Basic
public import Preliminaries.CohomologyOnSites.TorAmplitude.Restriction
public import Preliminaries.Injectives.KInjective.RightAdjointOfExact
public import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Descent.EtaleLocal.Properties
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.RegularImmersion.FibrePrincipalDictionary
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.NonFlatLocusFibreDimension
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.Schemes.QuasiCoherent.IdealSheafComap

/-!
# Base change of relatively perfect objects of algebraic spaces

Let `f : X ⟶ Y` be a flat morphism of algebraic spaces over a scheme `S`, locally of finite
presentation, let `g : Y' ⟶ Y` be a morphism, `X' = Y' ×_Y X` and `g' : X' ⟶ X` the projection.
The derived pullback `L(g')^*` carries `Y`-perfect objects of `D(𝒪_X)` to `Y'`-perfect objects of
`D(𝒪_{X'})` ([Stacks, Tag 0DKT]).  This file has the part on Tor amplitude: how it is read at the
geometric points and on a slice.

## Main results

* `AlgebraicGeometry.RingedSite.hasTorAmplitudeCanonical_derivedModuleFiber_derivedRestriction_iff`
  states that on a ringed site, the derived stalk of a restriction to a slice at a lifted point
  `Φ.over x` has Tor amplitude in `[a, b]` exactly when the derived stalk at `Φ` does.

## References

* [Stacks Project, Tag 0DKT](https://stacks.math.columbia.edu/tag/0DKT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.TorAmplitude

universe u v w d

/-! ### Tor amplitude of a stalk at a lifted point -/

namespace AlgebraicGeometry.RingedSite

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable (X : RingedSite.{u, v, w}) [LocallySmall.{w} X.C]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] sliceRestrictionPreservesFiniteLimits
  sliceRestrictionPreservesFiniteColimits

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Tor amplitude of a stalk at a lifted point.** For a point `Φ` of a ringed site, an object `V`
and `x ∈ Φ.fiber V`, the derived stalk of `E|_V` at the lifted point `Φ.over x` has Tor amplitude in
`[a, b]` over `(𝒪|_V)_{Φ.over x}` exactly when the derived stalk `E_Φ` has Tor amplitude in `[a, b]`
over `𝒪_Φ`. -/
theorem hasTorAmplitudeCanonical_derivedModuleFiber_derivedRestriction_iff
    (Φ : X.J.Point.{w}) {V : X.C} (x : Φ.fiber.obj V)
    (E : RingedSite.DerivedModules X) (a b : ℤ) :
    HasTorAmplitudeCanonical (((Φ.over x).presheafFiber (A := CommRingCat.{w})).obj
        (X.over V).O.obj)
      ((DCAG.derivedModuleFiber (Φ.over x) (X.over V).O).obj
        ((derivedRestriction X V).obj E)) a b ↔
      HasTorAmplitudeCanonical ((Φ.presheafFiber (A := CommRingCat.{w})).obj X.O.obj)
        ((DCAG.derivedModuleFiber Φ X.O).obj E) a b := by
  let K := DerivedCategory.Q.objPreimage E
  let eK : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  let Fib := DCAG.sheafModuleFiberOfCommRing Φ X.O
  let Fib' := DCAG.sheafModuleFiberOfCommRing (Φ.over x) (X.over V).O
  let Res := SheafOfModules.overFunctor.{w}
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O) V
  let e₁ : (DCAG.derivedModuleFiber (Φ.over x) (X.over V).O).obj
        ((derivedRestriction X V).obj E) ≅
      DerivedCategory.Q.obj ((Fib'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((Res.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
    (DCAG.derivedModuleFiber (Φ.over x) (X.over V).O).mapIso
        ((derivedRestriction X V).mapIso eK.symm ≪≫
          Res.mapDerivedCategoryFactors.app K) ≪≫
      Fib'.mapDerivedCategoryFactors.app _
  let e₂ : (DCAG.derivedModuleFiber Φ X.O).obj E ≅
      DerivedCategory.Q.obj ((Fib.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    (DCAG.derivedModuleFiber Φ X.O).mapIso eK.symm ≪≫ Fib.mapDerivedCategoryFactors.app K
  have key := DCAG.hasTorAmplitudeCanonical_sheafModuleFiber_over_iff Φ x X.O K a b
  exact ((hasTorAmplitudeCanonical_iff_of_iso e₁ a b).trans
    (key.trans (hasTorAmplitudeCanonical_iff_of_iso e₂ a b).symm))

end AlgebraicGeometry.RingedSite

/-! ### Tor amplitude of the relative stalks -/

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

section BaseChange

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hfl : IsFlat B S hS f.hom)
  (hlfp : IsLocallyOfFinitePresentation B S hS f.hom)

/-- The Tor clause of relative perfectness, read at the geometric points: every object of the
small étale site of `X` is covered by objects `V` over which the derived stalks of `E` at all
geometric points lifting to `V` have Tor amplitude in one interval `[a, b]` over `f⁻¹𝒪_Y`. -/
theorem exists_cover_hasTorAmplitudeCanonical_relativeStalk
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hfl hlfp E)
    (U : (inverseImageRingedSite B S hS f).C) :
    ∃ R : Presieve U, Sieve.generate R ∈ (inverseImageRingedSite B S hS f).J U ∧
      ∀ ⦃V : (inverseImageRingedSite B S hS f).C⦄ (k : V ⟶ U), R k → ∃ a b : ℤ,
        ∀ (x : GeometricPoint B S hS X.1) (_ : (etaleSitePoint B S hS X.1 x X.2).fiber.obj V),
          HasTorAmplitudeCanonical (relativeStalkRing f x)
            ((DCAG.derivedModuleFiber (etaleSitePoint B S hS X.1 x X.2)
              (inverseImageRingedSite B S hS f).O).obj ((derivedScalarRestriction B S hS f).obj E))
            a b := by
  obtain ⟨R, hR, h⟩ := hE.2 U
  refine ⟨R, hR, fun V k hk ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := h k hk
  exact ⟨a, b, fun x p ↦
    (RingedSite.hasTorAmplitudeCanonical_derivedModuleFiber_derivedRestriction_iff
      (inverseImageRingedSite B S hS f) (etaleSitePoint B S hS X.1 x X.2) p _ a b).1
      (DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitudeCanonical_derivedModuleFiber
        _ _ a b hab ((etaleSitePoint B S hS X.1 x X.2).over p))⟩

end BaseChange

end AlgebraicGeometry.Space

end
