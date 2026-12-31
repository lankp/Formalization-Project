/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/SchemeSheafPseudoCoherentHomQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.Simplicial.ExtChangeOfUniverse
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineSheafPseudoCoherentHomQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkComposition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffineDerivedPresentation
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAffineTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeIsoModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeOpenComplexModel
public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
public import Preliminaries.CohomologyOnSites.Cech.FirstVanishingAndSections
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
public import Preliminaries.CohomologyOnSites.Cech.VanishingOnCofinalCoverings
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.RestrictionAlongAFunctorOfSites
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.WeakSerreAcrossTopologies
public import Preliminaries.CommutativeAlgebra.CohomologyPresheaf.SiteSectionsComparison
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.ModulesOnSites.LocallyRingedSites.MorphismsGeneral
public import Preliminaries.ModulesOnSites.RingedToposSmallModel
public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteModules
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardAlongDenseSubsite
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismComp
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.SectionsEpi
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.EtaleCohomology.CechComparison.AssociatedModuleOnCoarserTopologies
public import SchemeTheory.EtaleCohomology.Descent.Module.AmitsurAcyclic
public import SchemeTheory.EtaleCohomology.EtaleZariskiCohomology
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationComponentLift
public import SchemeTheory.EtaleCohomology.StrictlyHenselianVanishing
public import SchemeTheory.LimitsOfSchemes.General.Approximation
public import SchemeTheory.LimitsOfSchemes.GenericPoints
public import SchemeTheory.LimitsOfSchemes.ProperFinitePresentationLimit
public import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels
public import SchemeTheory.MorphismsOfSchemes.Dominant.GenericPoints
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.ProperComplementExtension
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.ProEtaleCohomology.ProEtale.Site.GeometricPointStalk
public import SchemeTheory.Schemes.Valuative.Specialization
public import SchemeTheory.TopologiesOnSchemes.AffineRefinement
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleBaseChangeNaturality
public import SchemeTheory.TopologiesOnSchemes.CartesianModulesOnAffineSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.ContainingSet
public import SchemeTheory.TopologiesOnSchemes.Fppf.Equivalence
public import SchemeTheory.TopologiesOnSchemes.Ph.ProperImmersion
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct
public import SchemeTheory.TopologiesOnSchemes.StandardCoveringSingletonReduction
public import SchemeTheory.TopologiesOnSchemes.Vtopology.CoveringExistence
import Preliminaries.Tags.StacksAttribute

/-!
# Derived internal Hom from a pseudo-coherent object on a scheme

Let `Y` be a scheme, `E` a pseudo-coherent object of `D(𝒪_Y)` and `F` an object of `D⁺_QCoh(𝒪_Y)`.
Then `Rℋom(E, F)` has quasi-coherent cohomology. The question is local, so the affine case suffices.

## Main results

* `AlgebraicGeometry.derivedCategoryB_derivedSheafHom_of_isPseudoCoherent`

## References

* [Stacks Project, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks Project, Tag 08DL](https://stacks.math.columbia.edu/tag/08DL)
* [Stacks Project, Tag 08CC](https://stacks.math.columbia.edu/tag/08CC)
* [Stacks Project, Tag 01BE](https://stacks.math.columbia.edu/tag/01BE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

open DCAG.SheafOfModules

/-- Restriction along an open immersion maps bounded below objects to bounded below objects. -/
theorem isBoundedBelow_restrictFunctor_mapDerivedCategory {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsOpenImmersion g] (K : DerivedCategory (StructureSheafModules Y.sheaf))
    (hK : DerivedCategoryB.IsBoundedBelow K) :
    DerivedCategoryB.IsBoundedBelow
      ((Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj K) := by
  obtain ⟨n₀, hn₀⟩ := hK
  exact ⟨n₀, fun m hm ↦ ((Scheme.Modules.restrictFunctor g).map_isZero (hn₀ m hm)).of_iso
    ((CategoryTheory.Functor.mapDerivedCategoryHomologyIso (Scheme.Modules.restrictFunctor g) m).app
      K)⟩

/-- Restriction along an open immersion maps `D⁺_QCoh` to `D⁺_QCoh`. -/
theorem derivedCategoryBPlus_restrictFunctor_mapDerivedCategory {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsOpenImmersion g] (K : DerivedCategory (StructureSheafModules Y.sheaf))
    (hK : DerivedCategoryB.derivedCategoryBPlus
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf) K) :
    DerivedCategoryB.derivedCategoryBPlus (SheafOfModules.isQuasicoherent X.ringCatSheaf)
      ((Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj K) :=
  ⟨isBoundedBelow_restrictFunctor_mapDerivedCategory g K hK.1,
    isQuasicoherent_homology_restrictFunctor_mapDerivedCategory g hK.2⟩

/-- On an affine scheme `W`, `Rℋom(E, F)` has quasi-coherent cohomology for `E` pseudo-coherent and
`F` in `D⁺_QCoh(𝒪_W)`. -/
theorem derivedCategoryB_derivedSheafHom_of_isPseudoCoherent_of_isAffine (W : Scheme.{u})
    [IsAffine W] (E F : DerivedCategory (StructureSheafModules W.sheaf))
    (hE : RingedSpace.IsPseudoCoherent (X := W.toRingedSpace) E)
    (hF : DerivedCategoryB.derivedCategoryBPlus
      (SheafOfModules.isQuasicoherent W.ringCatSheaf) F) :
    DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent W.ringCatSheaf)
      (((DCAG.SheafOfModules.derivedSheafHom W.sheaf).obj (op E)).obj F) := by
  have h := derivedCategoryBPlus_affineDerivedSheafHom_of_isPseudoCoherent_of_derivedCategoryBPlus
    Γ(W, ⊤) _
    ((AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPseudoCoherent_derivedPullback
      (W.isoSpec.inv).toLRSHom.toShHom E hE).of_iso
        ((AlgebraicGeometry.Scheme.Modules.derivedRestrictIsoDerivedPullback W.isoSpec.inv).app
          E).symm) _
    (derivedCategoryBPlus_restrictFunctor_mapDerivedCategory W.isoSpec.inv F hF)
  intro n
  refine DCAG.Descent.isQuasicoherent_of_restrictFunctor_zariski
    (fun _ : PUnit.{u + 1} ↦ W.isoSpec.inv)
    (by simpa using Scheme.Hom.opensRange_of_isIso W.isoSpec.inv) _ fun _ ↦ ?_
  refine (SheafOfModules.isQuasicoherent (Spec Γ(W, ⊤)).ringCatSheaf).prop_of_iso
    ((CategoryTheory.Functor.mapDerivedCategoryHomologyIso
      (Scheme.Modules.restrictFunctor W.isoSpec.inv) n).app _) ?_
  exact (SheafOfModules.isQuasicoherent (Spec Γ(W, ⊤)).ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor _ n).mapIso
      (DCAG.SheafOfModules.derivedSheafHomSchemeIsoIso W.isoSpec.inv E F)).symm (h.2 n)

/-- On a scheme `Y`, `Rℋom(E, F)` has quasi-coherent cohomology for `E` pseudo-coherent and `F` in
`D⁺_QCoh(𝒪_Y)`. -/
@[stacks 0A6H "part (1)"]
theorem derivedCategoryB_derivedSheafHom_of_isPseudoCoherent (Y : Scheme.{u})
    (E F : DerivedCategory (StructureSheafModules Y.sheaf))
    (hE : RingedSpace.IsPseudoCoherent (X := Y.toRingedSpace) E)
    (hF : DerivedCategoryB.derivedCategoryBPlus
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf) F) :
    DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
      (((DCAG.SheafOfModules.derivedSheafHom Y.sheaf).obj (op E)).obj F) := by
  intro n
  refine DCAG.Descent.isQuasicoherent_of_restrictFunctor_zariski
    (fun U : Y.affineOpens ↦ (U : Y.Opens).ι)
    (by simpa only [Scheme.Opens.opensRange_ι] using iSup_affineOpens_eq_top Y) _ fun U ↦ ?_
  have := DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits
    (R := Y.ringCatSheaf) (U : Y.Opens)
  have := DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits
    (R := Y.ringCatSheaf) (U : Y.Opens)
  have : IsAffine (U : Y.Opens).toScheme := U.2
  have hres := derivedCategoryB_derivedSheafHom_of_isPseudoCoherent_of_isAffine
    (U : Y.Opens).toScheme
    ((Scheme.Modules.restrictFunctor (U : Y.Opens).ι).mapDerivedCategory.obj E)
    ((Scheme.Modules.restrictFunctor (U : Y.Opens).ι).mapDerivedCategory.obj F)
    ((RingedSpace.isPseudoCoherent_derivedRestrictModules E hE (U : Y.Opens)).of_iso
      ((RingedSpace.derivedRestrictModulesIsoRestrictFunctor Y (U : Y.Opens)).app E))
    (derivedCategoryBPlus_restrictFunctor_mapDerivedCategory (U : Y.Opens).ι F hF)
  refine (SheafOfModules.isQuasicoherent (U : Y.Opens).toScheme.ringCatSheaf).prop_of_iso
    ((CategoryTheory.Functor.mapDerivedCategoryHomologyIso
      (Scheme.Modules.restrictFunctor (U : Y.Opens).ι) n).app _) ?_
  exact (SheafOfModules.isQuasicoherent (U : Y.Opens).toScheme.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor _ n).mapIso
      (DCAG.SheafOfModules.derivedSheafHomSchemeRestrictionIso (U : Y.Opens) E F)).symm
    (hres n)

end AlgebraicGeometry

end
