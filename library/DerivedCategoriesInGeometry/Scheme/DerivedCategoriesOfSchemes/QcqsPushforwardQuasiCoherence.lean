/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/QcqsPushforwardQuasiCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardQuasiCoherence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsPushforwardBounds
public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact

/-!
# Quasi-coherence of the derived direct image for a quasi-compact target

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes and `E` an object of
`D(𝒪_X)` with quasi-coherent cohomology. If `E` is bounded below or `Y` is quasi-compact, then
`Rf_* E` has quasi-coherent cohomology [Stacks, Tag 08D5], part (1). The first case follows from the
one of a module, and the second from the first by truncation.

## Main results

* `AlgebraicGeometry.derivedCategoryBPlus_derivedPushforward_obj_of_isGE`: the case of an object
  that is bounded below.
* `AlgebraicGeometry.isQuasicoherent_homologyFunctor_derivedPushforward`: the case of a
  quasi-compact target.

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
  (derivedPushforward derivedPushforwardUnit isIso_derivedPushforwardUnit_app_of_isKInjective)

namespace AlgebraicGeometry

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance]
  DCAG.Cohomology.UnboundedHigherDirectImage.isGrothendieckAbelian_moduleSheaves

variable {X Y : Scheme.{u}}

/-- The functor `Rf_*` commutes with the shift, as a right derived functor. -/
private noncomputable abbrev derivedPushforwardCommShift (f : X ⟶ Y)
    [IsGrothendieckAbelian.{u} (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))] :
    (derivedPushforward f.toLRSHom.toShHom).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift (derivedPushforward f.toLRSHom.toShHom)
    (derivedPushforwardUnit f.toLRSHom.toShHom)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
      (ComplexShape.up ℤ)) ℤ

/-- For a quasi-coherent module `M` the object `Rf_*(M[0])` is bounded below with quasi-coherent
cohomology. -/
theorem derivedCategoryBPlus_derivedPushforward_singleFunctor_obj (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (hM : M.IsQuasicoherent) :
    DerivedCategoryB.derivedCategoryBPlus
      (SheafOfModules.isQuasicoherent (structureSheafRing Y.toRingedSpace))
      ((derivedPushforward f.toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor
          (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) 0).obj M)) := by
  have _ := SheafOfModules.isGrothendieckAbelianU.{u, u, u} (structureSheafRing X.toRingedSpace)
  let _ := derivedPushforwardCommShift f
  refine ⟨(DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).2
    ⟨0, isGE_derivedPushforward_obj f _ 0 inferInstance⟩, fun n ↦ ?_⟩
  exact DCAG.SmallDerivedCategory.prop_homologyFunctor_obj_singleFunctor_obj
    (modulePushforward f.toLRSHom.toShHom) (derivedPushforward f.toLRSHom.toShHom)
    (derivedPushforwardUnit f.toLRSHom.toShHom)
    (fun I hI ↦ isIso_derivedPushforwardUnit_app_of_isKInjective f.toLRSHom.toShHom I hI)
    (SheafOfModules.isQuasicoherent (structureSheafRing Y.toRingedSpace)) M
    (fun p ↦ @DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_higherDirectImage
      X Y f ‹_› ‹_› M (hM : (M : X.Modules).IsQuasicoherent) p) 0 n

/-- If `E` is bounded below with quasi-coherent cohomology, then so is `Rf_* E`. -/
theorem derivedCategoryBPlus_derivedPushforward_obj_of_isGE (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) i).obj E).IsQuasicoherent)
    (a : ℤ) (hE : E.IsGE a) :
    DerivedCategoryB.derivedCategoryBPlus
      (SheafOfModules.isQuasicoherent (structureSheafRing Y.toRingedSpace))
      ((derivedPushforward f.toLRSHom.toShHom).obj E) := by
  have _ := SheafOfModules.isGrothendieckAbelianU.{u, u, u} (structureSheafRing X.toRingedSpace)
  let _ := derivedPushforwardCommShift f
  have _ : (derivedPushforward f.toLRSHom.toShHom).IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated
      (modulePushforward f.toLRSHom.toShHom) _ (derivedPushforwardUnit f.toLRSHom.toShHom)
  exact DerivedCategoryB.derivedCategoryBPlus_map_obj_of_isGE
    (derivedPushforward f.toLRSHom.toShHom) _
    (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre Y)
    (fun L m hL ↦ isGE_derivedPushforward_obj f L m hL) E a hE
    (fun q ↦ derivedCategoryBPlus_derivedPushforward_singleFunctor_obj f _ (hcoh q))

/-- Let `f` be quasi-compact and quasi-separated and `Y` quasi-compact. If `E` has quasi-coherent
cohomology, then so has `Rf_* E`. -/
theorem isQuasicoherent_homologyFunctor_derivedPushforward (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace Y]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) i).obj E).IsQuasicoherent)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).obj
      ((derivedPushforward f.toLRSHom.toShHom).obj E)).IsQuasicoherent := by
  obtain ⟨N, hN⟩ := exists_isIso_homologyFunctor_map_derivedPushforward_truncGEπ f
  let PX := SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)
  have hcohGE : ∀ j : ℤ, PX ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj
      ((DerivedCategory.TStructure.t.truncGE (i - (N : ℤ))).obj E)) := fun j ↦
    @DCAG.SmallDerivedCategory.prop_homologyFunctor_truncGE_obj _ _ _ _ PX _
      (containsZero_isQuasicoherent X) E hcoh (i - (N : ℤ)) j
  have hBplus := derivedCategoryBPlus_derivedPushforward_obj_of_isGE f
    ((DerivedCategory.TStructure.t.truncGE (i - (N : ℤ))).obj E) hcohGE (i - (N : ℤ))
    inferInstance
  have _ := hN E hcoh (i - (N : ℤ)) i (by lia)
  exact (SheafOfModules.isQuasicoherent (structureSheafRing Y.toRingedSpace)).prop_of_iso
    (asIso ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).map
      ((derivedPushforward f.toLRSHom.toShHom).map
        ((DerivedCategory.TStructure.t.truncGEπ (i - (N : ℤ))).app E)))).symm (hBplus.2 i)

end AlgebraicGeometry

end
