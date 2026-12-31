/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ZariskiSite.Morphisms
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.PropertiesOfSchemes.Normal
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Birational.DirectImage
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.HigherDirectImage
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.StructureUnit

/-!
# The structure sheaf along a proper birational morphism to a normal scheme

Let `h : V ⟶ T` be a proper birational morphism from a reduced scheme to a normal Noetherian scheme.
Then `𝒪_T ≅ Rh_*𝒪_V` if and only if `R^i h_*𝒪_V = 0` for `i > 0`.

## Main results

* `DCAG.DirectImageLocalization.isStructureUnitIso_iff_of_isIso_app`: the equivalence for a
  quasi-compact and quasi-separated morphism of schemes with `𝒪_T ≅ h_*𝒪_V`.
* `DCAG.DirectImageLocalization.isStructureUnitIso_iff_of_isBirational`: the birational
  case.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 8.19.

## Tags

birational morphism, higher direct image, rational singularities
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver
open DCAG.AlgebraicSpace DCAG.IntegralTransform.Elliptic

universe u

namespace DCAG.DirectImageLocalization

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {V T : BigFppfOver B S hS}

/-- Let `h : V ⟶ T` be a quasi-compact and quasi-separated morphism of schemes with
`𝒪_T ≅ h_*𝒪_V`.  Then `𝒪_T ≅ Rh_*𝒪_V` if and only if `R^i h_*𝒪_V = 0` for `i > 0`. -/
theorem isStructureUnitIso_iff_of_isIso_app (h : V ⟶ T)
    [QuasiCompact ((toScheme B S hS).map h)] [QuasiSeparated ((toScheme B S hS).map h)]
    (hh : ∀ U : ((toScheme B S hS).obj T).Opens, IsIso (((toScheme B S hS).map h).app U)) :
    IsStructureUnitIso (schemeSpaceMap h) ↔ ∀ i : ℕ, 0 < i →
      IsZero (((Scheme.Modules.pushforward ((toScheme B S hS).map h)).rightDerived i).obj
        (SheafOfModules.unit _)) := by
  refine Iff.trans ⟨fun hu ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
    (Scheme.Modules.nonempty_structureSheaf_iso_derivedPushforward_iff _ hh)
  · have : IsIso (schemeStructureUnit ((toScheme B S hS).map h)) :=
      (isIso_schemeStructureUnit_iff h).2 hu
    exact ⟨asIso (schemeStructureUnit ((toScheme B S hS).map h))⟩
  · have := isIso_schemeAssociatedPushMap_app h _
      (Scheme.Modules.isQuasicoherent_homology_structureSheaf _)
    exact isStructureUnitIso_of_iso _ <| (schemeAssociatedStructureIso T).symm ≪≫
      (schemeAssociated T).mapIso e ≪≫ asIso ((schemeAssociatedPushMap h).app _) ≪≫
        (push (schemeSpaceMap h)).mapIso (schemeAssociatedStructureIso V)

/-- **Remark 8.19** (`rem:birational-definitions`), the condition: let `h : V ⟶ T` be a proper
birational morphism from a reduced scheme to a normal Noetherian scheme.  Then `𝒪_T ≅ Rh_*𝒪_V` if
and only if `R^i h_*𝒪_V = 0` for `i > 0`.

Source statement: "Thus, for regular $\widetilde{X}$, the condition
$\mathcal{O}_X \cong \mathbf{R}h_\ast\mathcal{O}_{\widetilde{X}}$ means that
$\mathbf{R}^ih_\ast\mathcal{O}_{\widetilde{X}} = 0$ for $i > 0$."

A regular scheme is reduced.  The direct images are those of modules on the Zariski sites. -/
@[paper Lan26m "rem:birational-definitions" "(vanishing)"]
theorem isStructureUnitIso_iff_of_isBirational {h : V ⟶ T}
    (hb : IsBirational ((toScheme B S hS).map h))
    [_root_.AlgebraicGeometry.IsProper ((toScheme B S hS).map h)]
    [IsLocallyNoetherian ((toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsNormal ((toScheme B S hS).obj T)]
    [IsReduced ((toScheme B S hS).obj V)] :
    IsStructureUnitIso (schemeSpaceMap h) ↔ ∀ i : ℕ, 0 < i →
      IsZero (((Scheme.Modules.pushforward ((toScheme B S hS).map h)).rightDerived i).obj
        (SheafOfModules.unit _)) :=
  isStructureUnitIso_iff_of_isIso_app h hb.isIso_app

end DCAG.DirectImageLocalization
