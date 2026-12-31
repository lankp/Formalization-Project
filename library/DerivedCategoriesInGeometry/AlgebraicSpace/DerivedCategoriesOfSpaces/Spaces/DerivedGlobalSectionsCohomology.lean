/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedGlobalSectionsCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentDerivedPushforwardAffine
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableDenseSchematicLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Properties.Charts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedGlobalSectionsAtModel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSeparator
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceDescent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparison
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPushforwardTrace
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedPushforward.Existence
public import Preliminaries.CohomologyOnSites.DerivedPushforward.LerayForUnboundedSections
public import Preliminaries.CohomologyOnSites.DerivedPushforward.MorphismsToDirectImageOfKInjective
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.HomBicomplexCohomology
public import Preliminaries.DerivedCategories.HomotopyCategory.HomComplexFromSingle
public import Preliminaries.Injectives.Ext.SpectralSequenceIntoFunctoriality
public import Preliminaries.Injectives.KInjective.RightAdjointOfExact
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.FlatUnit
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import SchemeTheory.Descent.LocalProperties.Regular
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization

/-!
# The cohomology of `RΓ(X, -)` on an algebraic space

For an algebraic space `X` and `A` in `D(𝒪_X)`, the degree-`n` cohomology of `RΓ(X, A)` is the group
of morphisms `𝒪_X[0] ⟶ A[n]` of `D(𝒪_X)`.

## Main results

* `AlgebraicGeometry.Space.isZero_homology_derivedModuleGlobalSectionsSmallEtale_iff`:
  `H^n(X, A) = 0` exactly when every morphism `𝒪_X[0] ⟶ A[n]` vanishes.
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
attribute [local instance] ModuleCat.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.SiteModules CochainComplex.HomComplex

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] ModuleCat.hasDerivedCategory

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- On a K-injective complex `I`, `RΓ(X, I)` is `Γ(X, I)`. -/
theorem nonempty_derivedModuleGlobalSectionsSmallEtaleAtModel_iso (Y : AlgebraicSpaces B S hS)
    (I : CochainComplex (Modules.{u, u} B S hS Y.1 Y.2) ℤ) [I.IsKInjective] :
    Nonempty ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS Y.1 Y.2).obj
        (DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj (((moduleGlobalSectionsSmallEtale.{u, u} B S hS Y.1
        Y.2).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := by
  have := isGrothendieckAbelian_modules B S hS Y.1 Y.2
  let q := HomotopyCategory.quotient (Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ)
  let Γh := (moduleGlobalSectionsSmallEtale.{u, u} B S hS Y.1 Y.2).mapHomotopyCategory
    (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let α := Γh.totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ))
  have hαI : IsIso (α.app (q.obj I)) :=
    DCAG.Cohomology.UnboundedComplexes.isIso_app_of_isKInjective Γh DerivedCategory.Qh _ α I
      inferInstance
  exact ⟨(derivedModuleGlobalSectionsSmallEtaleAtModel B S hS Y.1 Y.2).mapIso
      ((DerivedCategory.quotientCompQhIso _).app I).symm ≪≫
    (asIso (α.app (q.obj I))).symm ≪≫ (DerivedCategory.quotientCompQhIso _).app _⟩

/-- **`H^n(Γ(X, I)) = 0` exactly when `𝒪_X[0]` has no nonzero map to `I[n]` in the homotopy
category**, for a complex `I` of `𝒪_X`-modules. -/
theorem exactAt_moduleGlobalSectionsSmallEtale_iff (Y : AlgebraicSpaces B S hS)
    (I : CochainComplex (Modules.{u, u} B S hS Y.1 Y.2) ℤ) (n : ℤ) :
    (((moduleGlobalSectionsSmallEtale.{u, u} B S hS Y.1 Y.2).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I).ExactAt n ↔
      Subsingleton ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
          ((CochainComplex.singleFunctor _ 0).obj (SheafOfModules.unit
            (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))) ⟶
        (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj (I⟦n⟧)) := by
  let F := forget₂ (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS Y.1 Y.2))
    AddCommGrpCat.{u + 1}
  let K := ((moduleGlobalSectionsSmallEtale.{u, u} B S hS Y.1 Y.2).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj I
  let O := SheafOfModules.unit
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)
  let eK : ((preadditiveCoyoneda.obj (op O)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ≅
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
    (NatIso.mapHomologicalComplex (coyonedaUnitGlobalSectionsIso
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
        (ComplexShape.up ℤ)).app I
  have hF : ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).ExactAt n ↔ K.ExactAt n :=
    (K.sc n).exact_map_iff_of_faithful F
  rw [← hF, show ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).ExactAt n ↔
      (((preadditiveCoyoneda.obj (op O)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        I).ExactAt n from ⟨fun h ↦ h.of_iso eK.symm, fun h ↦ h.of_iso eK⟩,
    HomologicalComplex.exactAt_iff_isZero_homology, AddCommGrpCat.isZero_iff_subsingleton]
  exact ((HomologicalComplex.homologyMapIso
    (CochainComplex.HomBicomplex.homComplexSingleIso O I).symm n).addCommGroupIsoToAddEquiv.trans
      ((CochainComplex.HomComplex.homologyAddEquiv _ I n).trans
        CochainComplex.HomComplex.CohomologyClass.homAddEquiv)).toEquiv.subsingleton_congr

/-- **`H^n(X, A) = 0` exactly when `Hom(𝒪_X[0], A[n]) = 0`.** For `A` in `D(𝒪_X)` the degree-`n`
cohomology of `RΓ(X, A)` vanishes if and only if every morphism `𝒪_X[0] ⟶ A⟦n⟧` of `D(𝒪_X)` is
zero. -/
theorem isZero_homology_derivedModuleGlobalSectionsSmallEtale_iff (Y : AlgebraicSpaces B S hS)
    (A : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)) (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor
        (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS Y.1 Y.2)) n).obj
          ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS Y.1 Y.2).obj A)) ↔
      ∀ g : (DerivedCategory.singleFunctor _ 0).obj
          (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS Y.1 Y.2).O))) ⟶
        A⟦n⟧, g = 0 := by
  let q := HomotopyCategory.quotient (Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ)
  obtain ⟨I, hI, ⟨eA⟩⟩ := exists_isKInjective_iso_modules B S hS A
  have := hI
  obtain ⟨e₁⟩ := nonempty_derivedModuleGlobalSectionsSmallEtaleAtModel_iso Y I
  let R := ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS Y.1 Y.2)
  let K := ((moduleGlobalSectionsSmallEtale.{u, u} B S hS Y.1 Y.2).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj I
  let O := SheafOfModules.unit
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)
  let e₂ := (DerivedCategory.homologyFunctor R n).mapIso
      ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS Y.1 Y.2).mapIso eA ≪≫ e₁) ≪≫
    (DerivedCategory.homologyFunctorFactors R n).app K
  -- morphisms in the homotopy category into a K-injective complex are morphisms in `D(𝒪_X)`
  let e₃ : (q.obj ((CochainComplex.singleFunctor _ 0).obj O) ⟶ q.obj (I⟦n⟧)) ≃
      ((DerivedCategory.singleFunctor _ 0).obj O ⟶ A⟦n⟧) :=
    (Equiv.ofBijective _ (CochainComplex.IsKInjective.Qh_map_bijective
        (q.obj ((CochainComplex.singleFunctor _ 0).obj O)) (I⟦n⟧))).trans
      (Iso.homCongr
        ((DerivedCategory.quotientCompQhIso _).app _ ≪≫
          ((DerivedCategory.singleFunctorIsoCompQ _ 0).app O).symm)
        ((DerivedCategory.quotientCompQhIso _).app _ ≪≫
          (DerivedCategory.Q.commShiftIso n).app I ≪≫ (shiftFunctor _ n).mapIso eA.symm))
  have h : IsZero (K.homology n) ↔ Subsingleton _ :=
    (K.exactAt_iff_isZero_homology n).symm.trans
      (exactAt_moduleGlobalSectionsSmallEtale_iff Y I n)
  exact (e₂.isZero_iff.trans h).trans (e₃.subsingleton_congr.trans
    ⟨fun h g ↦ h.elim g 0, fun h ↦ ⟨fun a b ↦ (h a).trans (h b).symm⟩⟩)

end AlgebraicGeometry.Space

end
