/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedPerfectPseudoCoherentTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DefiningIdealSheafKernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSmallEtaleSite
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtalePseudoCoherentDescent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtalePerfectForward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SchemeBiduality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionUpperShriekDualizing
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackLocality
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDual
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualLeftDual
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RingedSitePerfectnessFromTheSpace
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.RingedSiteComparison
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedTensor.BraidingNatIso
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorMonoidalClosed
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedRestrictionMonoidal
public import Preliminaries.CohomologyOnSites.Perfect.SiteEquivalenceTransport
public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
public import Preliminaries.CohomologyOnSites.PseudoCoherent.CoherentModules
public import Preliminaries.CohomologyOnSites.PseudoCoherent.CohomologyBoundedAbove
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowCoreflection
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackCoherence
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkTensorSheafifyLocallySmall
public import Preliminaries.ModulesOnSites.Sheaf.TensorFiniteness
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatExactPairing
public import Preliminaries.SheavesOfModules.LeftDualOnSpace
public import Preliminaries.SheavesOfModules.OnSpace
public import Preliminaries.SheavesOnSpaces.RingedSpace.PushforwardStructureSheaf
public import Preliminaries.SitesAndSheaves.Category.ModuleCat.Sheaf.StalkInverseImageModules
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFinitePresentation
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleVanishing
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffective
public import SchemeTheory.Schemes.QuasiCoherent.AffineIsoCriterion
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Perfect and pseudo-coherent complexes on a scheme and on the algebraic space it represents

Let `T` be a scheme in the big fppf site over `S` and `h_T` the algebraic space it represents.  The
equivalence of modules on the small étale sites of `T` and of `h_T` preserves perfect and
`m`-pseudo-coherent objects.  The functor `ε^*` from `D(𝒪_T)` to the derived category of `h_T` takes
perfect objects to perfect objects and reflects `m`-pseudo-coherence.

## Main results

* `AlgebraicGeometry.Space.isPerfect_representedModulePushforward`
* `AlgebraicGeometry.Space.isPseudoCoherentFrom_representedModuleRestriction`
* `AlgebraicGeometry.Space.isPerfect_representedDerivedAssociatedModule`
* `AlgebraicGeometry.Space.isPseudoCoherentFrom_of_representedDerivedAssociatedModule`

## References

* [Stacks Project, Tag 08HE](https://stacks.math.columbia.edu/tag/08HE)
* [Stacks Project, Tag 08HF](https://stacks.math.columbia.edu/tag/08HF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The maps of structure sheaves over the inverse of the equivalence of small étale sites are
compatible with its counit. -/
theorem representedStructureMap_symm_counit_whiskerRight :
    Functor.whiskerRight (NatTrans.op (representedSmallEtaleEquivalence B S hS U).symm.counit)
        (ringStructureSheaf B S hS (yoneda.obj U)).obj =
      (representedStructureMap B S hS U).hom ≫
        (representedSmallEtaleEquivalence B S hS U).symm.inverse.op.whiskerLeft
          (representedStructureMapInverse B S hS U).hom := by
  ext : 2
  rfl

/-- The maps of structure sheaves over the inverse of the equivalence of small étale sites are
compatible with its unit. -/
theorem representedStructureMap_symm_unit_whiskerRight :
    (representedStructureMapInverse B S hS U).hom ≫
        (representedSmallEtaleEquivalence B S hS U).symm.functor.op.whiskerLeft
          (representedStructureMap B S hS U).hom ≫
        Functor.whiskerRight (NatTrans.op (representedSmallEtaleEquivalence B S hS U).symm.unit)
          (_root_.AlgebraicGeometry.SmallEtale.structureSheaf (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj =
      𝟙 (_root_.AlgebraicGeometry.SmallEtale.structureSheaf (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj := by
  ext : 2
  rfl

/-- The equivalence from modules on the small étale site of `T` to those on `h_T` is right exact. -/
instance preservesFiniteColimits_representedModulePushforward :
    PreservesFiniteColimits (representedModulePushforward B S hS U) :=
  inferInstanceAs (PreservesFiniteColimits (representedModuleEquivalence.{u, u} B S hS U).functor)

/-- The equivalence from modules on `h_T` to those on the small étale site of `T` is left exact. -/
instance preservesFiniteLimits_representedModuleRestriction :
    PreservesFiniteLimits (representedModuleRestriction B S hS U) :=
  inferInstanceAs (PreservesFiniteLimits (representedModuleEquivalence.{u, u} B S hS U).inverse)

/-- The equivalence from modules on `h_T` to those on the small étale site of `T` is right exact. -/
instance preservesFiniteColimits_representedModuleRestriction :
    PreservesFiniteColimits (representedModuleRestriction B S hS U) :=
  inferInstanceAs (PreservesFiniteColimits (representedModuleEquivalence.{u, u} B S hS U).inverse)

/-- The map of structure sheaves over the inverse of the equivalence of small étale sites is an
isomorphism. -/
instance isIso_representedStructureMapInverse :
    IsIso (representedStructureMapInverse B S hS U) := by
  rw [← ObjectProperty.isIso_hom_iff]
  exact IsIso.id _

attribute [local instance 10000] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective smallEtaleRingedSite_hasSheafify_over
  smallEtaleRingedSite_wEqualsLocallyBijective_over

/-- The equivalence from modules on the small étale site of `T` to those on `h_T` takes perfect
objects to perfect objects. -/
theorem isPerfect_representedModulePushforward
    (P : DerivedCategory (SheafOfModules.{u} (_root_.AlgebraicGeometry.SmallEtale.structureSheaf
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property)))
    (hP : (_root_.AlgebraicGeometry.smallEtaleRingedSite (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property).IsPerfect P) :
    (smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).IsPerfect
      ((representedModulePushforward B S hS U).mapDerivedCategory.obj P) :=
  RingedSite.isPerfect_pushforward_of_siteEquivalence
    (X := smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))
    (Y := _root_.AlgebraicGeometry.smallEtaleRingedSite (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property)
    (representedSmallEtaleEquivalence B S hS U).symm
    (hFc := isContinuous_representedSmallEtaleEquivalence_inverse B S hS U)
    (hIc := isContinuous_representedSmallEtaleEquivalence_functor B S hS U)
    (representedStructureMapInverse B S hS U) (representedStructureMap B S hS U)
    (representedStructureMap_symm_counit_whiskerRight B S hS U)
    (representedStructureMap_symm_unit_whiskerRight B S hS U)
    (hψ := isIso_representedStructureMap B S hS U) P hP

/-- The equivalence from modules on `h_T` to those on the small étale site of `T` takes
`m`-pseudo-coherent objects to `m`-pseudo-coherent objects. -/
theorem isPseudoCoherentFrom_representedModuleRestriction
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)))
    (m : ℤ)
    (hE : (smallEtaleRingedSite B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)).IsPseudoCoherentFrom E m) :
    (_root_.AlgebraicGeometry.smallEtaleRingedSite (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property).IsPseudoCoherentFrom
      ((representedModuleRestriction B S hS U).mapDerivedCategory.obj E) m :=
  RingedSite.isPseudoCoherentFrom_pushforward_of_siteEquivalence
    (Y := smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))
    (X := _root_.AlgebraicGeometry.smallEtaleRingedSite (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property)
    (representedSmallEtaleEquivalence B S hS U)
    (hFc := isContinuous_representedSmallEtaleEquivalence_functor B S hS U)
    (hIc := isContinuous_representedSmallEtaleEquivalence_inverse B S hS U)
    (representedStructureMap B S hS U) (representedStructureMapInverse B S hS U)
    (representedStructureMap_counit_whiskerRight B S hS U)
    (representedStructureMap_unit_whiskerRight B S hS U)
    (hψ := isIso_representedStructureMapInverse B S hS U) E m hE

attribute [local instance] SmallEtale.preservesFiniteLimits_associatedModule

/-- The functor of the equivalence of modules on the two small étale sites is additive. -/
local instance additive_representedModuleEquivalence_functor :
    (representedModuleEquivalence.{u, u} B S hS U).functor.Additive :=
  inferInstanceAs (representedModulePushforward B S hS U).Additive

/-! ### Pseudo-coherence on the Zariski site of a scheme -/

/-- An object of `D(𝒪_X)` that is `m`-pseudo-coherent on the small Zariski site of a scheme `X` is
`m`-pseudo-coherent on the ringed space `X`. -/
theorem isPseudoCoherentFrom_toRingedSpace_of_zariskiRingedSite (X : Scheme.{u})
    (E : DerivedCategory.{u + 1} X.Modules) (m : ℤ)
    (h : X.zariskiRingedSite.IsPseudoCoherentFrom E m) :
    RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace) E m :=
  (AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_ringedSite_iff X.toRingedSpace E m).1 h

/-! ### The comparison `ε^*` and the three properties -/

/-- If an object `P₀` of `D(𝒪_T)` is perfect, then so is `ε^*P₀`. -/
theorem isPerfect_representedDerivedAssociatedModule
    (P₀ : DerivedCategory.{u + 1} ((BigFppfOver.toScheme B S hS).obj U).Modules)
    (hP₀ : DCAG.Cohomology.PerfectComplexes.IsPerfect
      (X := ((BigFppfOver.toScheme B S hS).obj U).toRingedSpace) P₀) :
    (smallEtaleRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)).IsPerfect
      ((representedDerivedAssociatedModule B S hS U).obj P₀) := by
  have h₁ := DCAG.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect
    ((BigFppfOver.toScheme B S hS).obj U).toRingedSpace P₀ hP₀
  have h₂ := SmallEtale.isPerfectSmallEtale_of_isPerfectZariski (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property P₀ h₁
  obtain ⟨K, hK, ⟨e⟩⟩ := isPerfect_representedModulePushforward B S hS U _ h₂
  exact ⟨K, hK, ⟨e ≪≫ (DCAG.DerivedFunctor.mapDerivedCategoryCompIso
    (SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property)
    (representedModulePushforward B S hS U)).app P₀⟩⟩

/-- If `ε^*E₀` is `m`-pseudo-coherent for an object `E₀` of `D(𝒪_T)`, then so is `E₀`. -/
theorem isPseudoCoherentFrom_of_representedDerivedAssociatedModule
    (E₀ : DerivedCategory.{u + 1} ((BigFppfOver.toScheme B S hS).obj U).Modules) (m : ℤ)
    (h : (smallEtaleRingedSite B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)).IsPseudoCoherentFrom
        ((representedDerivedAssociatedModule B S hS U).obj E₀) m) :
    RingedSpace.IsPseudoCoherentFrom
      (X := ((BigFppfOver.toScheme B S hS).obj U).toRingedSpace) E₀ m := by
  obtain ⟨K, hK, ⟨f⟩⟩ := isPseudoCoherentFrom_representedModuleRestriction B S hS U _ m h
  have e : (representedModuleRestriction B S hS U).mapDerivedCategory.obj
      ((representedDerivedAssociatedModule B S hS U).obj E₀) ≅
      (SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).mapDerivedCategory.obj E₀ :=
    (representedModuleRestriction B S hS U).mapDerivedCategory.mapIso
      ((DCAG.DerivedFunctor.mapDerivedCategoryCompIso
        (SmallEtale.associatedModule (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property)
        (representedModulePushforward B S hS U)).app E₀).symm ≪≫
    ((CategoryTheory.Equivalence.mapDerivedCategory
      (representedModuleEquivalence.{u, u} B S hS U)).unitIso.app _).symm
  have h₂ : SmallEtale.IsPseudoCoherentFromSmallEtale (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property E₀ m := ⟨K, hK, ⟨f.trans e⟩⟩
  exact isPseudoCoherentFrom_toRingedSpace_of_zariskiRingedSite _ E₀ m
    (SmallEtale.isPseudoCoherentFromZariski_of_isPseudoCoherentFromSmallEtale
      (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property E₀ m h₂)

end AlgebraicGeometry.Space
