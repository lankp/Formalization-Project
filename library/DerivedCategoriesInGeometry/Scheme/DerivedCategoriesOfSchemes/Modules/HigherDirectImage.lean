/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedProjectionFormula
public import Preliminaries.Categories.Adjunction.MateOfInvertibleCounit
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.OpenImmersions
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardQuasiCoherence
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleRightDerived

/-!
# Higher direct images and the derived direct image

The cohomology sheaves of $\mathbf{R}f_*\mathcal{M}$ are the higher direct images
$R^if_*\mathcal{M}$.  So if $\mathcal{O}_X \cong f_*\mathcal{O}_Y$, then
$\mathcal{O}_X \cong \mathbf{R}f_*\mathcal{O}_Y$ if and only if the higher direct images of
$\mathcal{O}_Y$ vanish.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_homology_derivedPushforward_iso`: the cohomology
  sheaves.
* `AlgebraicGeometry.Scheme.Modules.nonempty_structureSheaf_iso_derivedPushforward_iff`: the
  structure sheaf.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 05TD and 079W.

## Tags

higher direct image, derived direct image, structure sheaf
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance 10000] HasDerivedCategory.standard

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The cohomology sheaf $H^i(\mathbf{R}f_*\mathcal{M})$ is the higher direct image
$R^if_*\mathcal{M}$.  This is AxiomMath's
`DCAG.DerivedFunctor.singleCompDerivedCompHomologyIsoRightDerived` for the direct image. -/
theorem nonempty_homology_derivedPushforward_iso (M : Sheaves Y) (i : ℕ) :
    Nonempty ((DerivedCategory.homologyFunctor (Sheaves X) (i : ℤ)).obj
      ((derivedPushforward f).obj ((DerivedCategory.singleFunctor (Sheaves Y) 0).obj M)) ≅
      ((Scheme.Modules.pushforward f).rightDerived i).obj M) :=
  let E := DCAG.DerivedFunctor.singleCompDerivedCompHomologyIsoRightDerived
    (RingedSpaceModuleAdjunction.modulePushforward f.toLRSHom.toShHom)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f.toLRSHom.toShHom)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardUnit f.toLRSHom.toShHom)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.exists_quasiIso_isKInjective
      Y.toRingedSpace) i
  ⟨E.app M⟩

/-- If $\mathcal{O}_X \cong f_*\mathcal{O}_Y$ and $R^if_*\mathcal{O}_Y = 0$ for $i > 0$, then
$\mathcal{O}_X \cong \mathbf{R}f_*\mathcal{O}_Y$. -/
private theorem nonempty_structureSheaf_iso_derivedPushforward (h : ∀ U : X.Opens, IsIso (f.app U))
    (h' : ∀ i : ℕ, 0 < i → IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj
      (SheafOfModules.unit _))) :
    Nonempty (structureSheaf X ≅ (derivedPushforward f).obj (structureSheaf Y)) := by
  let 𝒪 : DerivedCategory (Sheaves Y) :=
    (DerivedCategory.singleFunctor (Sheaves Y) 0).obj (SheafOfModules.unit _)
  let E := (derivedPushforward f).obj 𝒪
  have hGE : E.IsGE 0 := AlgebraicGeometry.isGE_derivedPushforward_obj f 𝒪 0 <|
    inferInstanceAs (((DerivedCategory.singleFunctor (Sheaves Y) 0).obj _).IsGE 0)
  have hLE : E.IsLE 0 := (DerivedCategory.isLE_iff _ _).2 fun i hi ↦ by
    lift i to ℕ using hi.le
    obtain ⟨e⟩ := nonempty_homology_derivedPushforward_iso f (SheafOfModules.unit _) i
    exact (h' i (by exact_mod_cast hi)).of_iso e
  obtain ⟨M, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE E 0
  obtain ⟨e₀⟩ := nonempty_homology_derivedPushforward_iso f (SheafOfModules.unit _) 0
  have : IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
    refine (Scheme.Modules.Hom.isIso_iff_isIso_app).2 fun V ↦ ?_
    rw [ConcreteCategory.isIso_iff_bijective]
    exact (ConcreteCategory.isIso_iff_bijective (f.app V)).1 (h V)
  let e₁ := asIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
  let e₂ := (DerivedCategory.singleFunctorCompHomologyFunctorIso (Sheaves X) 0).app M
  exact ⟨(DerivedCategory.singleFunctor (Sheaves X) 0).mapIso (e₁ ≪≫
    ((Scheme.Modules.pushforward f).rightDerivedZeroIsoSelf.app _).symm ≪≫ e₀.symm ≪≫
      (DerivedCategory.homologyFunctor (Sheaves X) 0).mapIso e ≪≫ e₂) ≪≫ e.symm⟩

/-- Let $f \colon Y \to X$ be such that $\mathcal{O}_X \to f_*\mathcal{O}_Y$ is an isomorphism.
There is an isomorphism $\mathcal{O}_X \cong \mathbf{R}f_*\mathcal{O}_Y$ if and only if
$R^if_*\mathcal{O}_Y = 0$ for $i > 0$. -/
theorem nonempty_structureSheaf_iso_derivedPushforward_iff (h : ∀ U : X.Opens, IsIso (f.app U)) :
    Nonempty (structureSheaf X ≅ (derivedPushforward f).obj (structureSheaf Y)) ↔ ∀ i : ℕ, 0 < i →
      IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj (SheafOfModules.unit _)) := by
  refine ⟨fun ⟨e⟩ i hi ↦ ?_, nonempty_structureSheaf_iso_derivedPushforward f h⟩
  obtain ⟨e'⟩ := nonempty_homology_derivedPushforward_iso f (SheafOfModules.unit _) i
  exact (DerivedCategory.isZero_of_isLE ((DerivedCategory.singleFunctor (Sheaves X) 0).obj
    (SheafOfModules.unit _)) 0 i (by exact_mod_cast hi)).of_iso
      (e'.symm ≪≫ (DerivedCategory.homologyFunctor (Sheaves X) i).mapIso e.symm)

end AlgebraicGeometry.Scheme.Modules
