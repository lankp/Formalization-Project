/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocallyPrincipalComplement
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EtaleLocality
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.EquivalenceOn
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedFourierMukai
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ZariskiSite.Equivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedProjectionFormula
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.UnitComparison
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded

/-!
# Derived pullbacks and direct images on the Zariski site and on the small étale site

Let `f : Y ⟶ X` be a morphism of schemes, and let `ε_X` be the morphism from the small étale site
of `X` to its Zariski site. There is an isomorphism `θ : Lf^* ∘ Lε_X^* ≅ Lε_Y^* ∘ Lf_Zar^*`. Its
mate `ρ : Lε_X^* ∘ Rf_{Zar,*} ⟶ Rf_* ∘ Lε_Y^*` is compatible with the units of the adjunctions
`Lf_Zar^* ⊣ Rf_{Zar,*}` and `Lf^* ⊣ Rf_*`, and it is an isomorphism on the complexes with
quasi-coherent cohomology if `f` is quasi-compact and quasi-separated. So such a unit is an
isomorphism on one of the two sites if and only if it is one on the other.

## Main results

* `DCAG.AlgebraicSpace.isIso_schemeAssociatedPushMap_app_and_unit`: `ρ` is an isomorphism,
  and it is compatible with the units.
* `DCAG.AlgebraicSpace.isIso_unit_app_iff_isIso_unit_app_schemeAssociated`: the units on the
  two sites.
* `DCAG.AlgebraicSpace.isIso_schemeStructureUnit_iff`: the morphisms `𝒪_X ⟶ Rf_*𝒪_Y` on the
  two sites.
* `DCAG.AlgebraicSpace.isZero_derivedPullback_iff_supp_subset`: supports.

## References

* [Lan26m] P. Lank, Lemma 2.5.
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 08FA](https://stacks.math.columbia.edu/tag/08FA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver
open DCAG.CategoricalPreliminaries DCAG.IntegralTransform.Elliptic
open DCAG.Mates

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y X : BigFppfOver B S hS}
  (f : Y ⟶ X)

/-! ### The comparison of the derived pullbacks -/

/-- **Lemma 2.5** (`lem:sites-comparison`), (3), derived pullbacks: for a morphism of schemes
`f : Y ⟶ X`, there is an isomorphism `θ : Lf^* ∘ Lε_X^* ≅ Lε_Y^* ∘ Lf_Zar^*` of functors on
`D(X_Zar)`.

Source statement: "Let $f\colon Y \to X$ be a morphism of schemes. On $D(X_{\textrm{Zar}})$, there
exists an isomorphism of functors
$$\theta\colon \mathbf{L}f^\ast \circ \mathbf{L}\varepsilon_X^\ast \to
\mathbf{L}\varepsilon_Y^\ast \circ \mathbf{L}f_{\textrm{Zar}}^\ast.$$" -/
@[paper Lan26m "lem:sites-comparison-morphisms" "(derived pullbacks)"]
theorem nonempty_schemeAssociated_comp_pull_iso :
    Nonempty (schemeAssociated X ⋙ pull (schemeSpaceMap f) ≅
      Scheme.Modules.derivedPullback ((toScheme B S hS).map f) ⋙ schemeAssociated Y) :=
  ⟨schemeAssociatedPullIso f⟩

/-! ### The comparison of the derived direct images -/

/-- For `f` quasi-compact and quasi-separated, `ρ` is an isomorphism at every object of
`D_qc(Y_Zar)`: the adjunctions restrict to the categories `D_qc`, on which `Lε_X^*` and `Lε_Y^*`
are equivalences. -/
theorem isIso_schemeAssociatedPushMap_app [QuasiCompact ((toScheme B S hS).map f)]
    [QuasiSeparated ((toScheme B S hS).map f)]
    (E : DerivedCategory ((toScheme B S hS).obj Y).Modules)
    (hE : DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj Y) E) :
    IsIso ((schemeAssociatedPushMap f).app E) :=
  isIso_mate_app_of_isEquivalenceOn _ _ (schemeAssociatedPullIso f).hom
    (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit X).1
    (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit Y).1
    (fun _ hE ↦ isQCohAll_dpull _ hE)
    (fun E hE ↦ isQuasicoherent_derivedPushforward_affineLocal ((toScheme B S hS).map f) ⟨E, hE⟩)
    (BaseChange.dqc_pull (schemeSpaceMap f))
    (BaseChange.dqc_push (schemeSpaceMap f)
      (quasiCompact_schemeMap_isQuasiCompact B S hS f inferInstance)
      ((isQuasiSeparated_yoneda_map_iff B S hS f).2 inferInstance)) E hE

/-- **Lemma 2.5** (`lem:sites-comparison`), (3), derived direct images: for `f : Y ⟶ X`
quasi-compact and quasi-separated, the mate `ρ : Lε_X^* ∘ Rf_{Zar,*} ⟶ Rf_* ∘ Lε_Y^*` of `θ` is an
isomorphism on `D_qc(Y_Zar)`, and `ρ_{Lf_Zar^*E} ∘ Lε_X^*(η^Zar_E) = Rf_*(θ_E) ∘ η_{Lε_X^*E}` for
the units `η^Zar` and `η` of the two adjunctions. The identity holds for every `E` in `D(X_Zar)`.

Source statement: "If $f$ is quasi-compact quasi-separated, then there exists an isomorphism of
functors $$\rho\colon \mathbf{L}\varepsilon_X^\ast \circ \mathbf{R}f_{\textrm{Zar},\ast} \to
\mathbf{R}f_\ast \circ \mathbf{L}\varepsilon_Y^\ast$$ on $D_{\operatorname{qc}}(Y_{\textrm{Zar}})$
with the following property. For every $E \in D_{\operatorname{qc}}(X_{\textrm{Zar}})$, the units
[...] satisfy $$\rho_{\mathbf{L}f_{\textrm{Zar}}^\ast E} \circ
\mathbf{L}\varepsilon_X^\ast(\eta^{\textrm{Zar}}_E) = \mathbf{R}f_\ast(\theta_E) \circ
\eta_{\mathbf{L}\varepsilon_X^\ast E}.$$" -/
@[paper Lan26m "lem:sites-comparison-morphisms"]
theorem isIso_schemeAssociatedPushMap_app_and_unit [QuasiCompact ((toScheme B S hS).map f)]
    [QuasiSeparated ((toScheme B S hS).map f)] :
    (∀ E, DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj Y) E →
      IsIso ((schemeAssociatedPushMap f).app E)) ∧
    ∀ E, (schemeAssociated X).map ((Scheme.Modules.derivedPullbackPushforwardAdjunction
          ((toScheme B S hS).map f)).unit.app E) ≫ (schemeAssociatedPushMap f).app
            ((Scheme.Modules.derivedPullback ((toScheme B S hS).map f)).obj E) =
      (pullPushAdj (schemeSpaceMap f)).unit.app ((schemeAssociated X).obj E) ≫
        (push (schemeSpaceMap f)).map ((schemeAssociatedPullIso f).hom.app E) :=
  ⟨isIso_schemeAssociatedPushMap_app f, map_unit_comp_mate_app _ _ _⟩

/-- **Lemma 2.5** (`lem:sites-comparison`), (3), units: for `f : Y ⟶ X` quasi-compact and
quasi-separated and `E ∈ D_qc(X_Zar)`, the unit `E ⟶ Rf_{Zar,*}Lf_Zar^*E` is an isomorphism if and
only if the unit `Lε_X^*E ⟶ Rf_*Lf^*Lε_X^*E` is.

Source statement: "In particular, $\eta^{\textrm{Zar}}_E$ is an isomorphism if, and only if,
$\eta_{\mathbf{L}\varepsilon_X^\ast E}$ is." -/
@[paper Lan26m "lem:sites-comparison-morphisms" "(units)"]
theorem isIso_unit_app_iff_isIso_unit_app_schemeAssociated
    [QuasiCompact ((toScheme B S hS).map f)] [QuasiSeparated ((toScheme B S hS).map f)]
    (E : DerivedCategory ((toScheme B S hS).obj X).Modules)
    (hE : DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj X) E) :
    IsIso ((Scheme.Modules.derivedPullbackPushforwardAdjunction
        ((toScheme B S hS).map f)).unit.app E) ↔
      IsIso ((pullPushAdj (schemeSpaceMap f)).unit.app ((schemeAssociated X).obj E)) :=
  isIso_unit_app_iff_of_isEquivalenceOn _ _ (schemeAssociatedPullIso f).hom
    (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit X).1
    (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit Y).1
    (fun _ hE ↦ isQCohAll_dpull _ hE)
    (fun E hE ↦ isQuasicoherent_derivedPushforward_affineLocal ((toScheme B S hS).map f) ⟨E, hE⟩)
    (BaseChange.dqc_pull (schemeSpaceMap f))
    (BaseChange.dqc_push (schemeSpaceMap f)
      (quasiCompact_schemeMap_isQuasiCompact B S hS f inferInstance)
      ((isQuasiSeparated_yoneda_map_iff B S hS f).2 inferInstance)) E hE

/-! ### The structure sheaves -/

/-- **Lemma 2.5** (`lem:sites-comparison`), (3), structure sheaves: for `f : Y ⟶ X` quasi-compact
and quasi-separated, `𝒪_X ⟶ Rf_*𝒪_Y` is an isomorphism on the Zariski sites if and only if it is
one on the small étale sites.

Source statement: "Consequently, $\mathcal{O}_{X_{\textrm{Zar}}} \to
\mathbf{R}f_{\textrm{Zar},\ast}\mathcal{O}_{Y_{\textrm{Zar}}}$ is an isomorphism if, and only if,
$\mathcal{O}_X \to \mathbf{R}f_\ast\mathcal{O}_Y$ is." -/
@[paper Lan26m "lem:sites-comparison-morphisms" "(structure sheaves)"]
theorem isIso_schemeStructureUnit_iff
    [QuasiCompact ((toScheme B S hS).map f)] [QuasiSeparated ((toScheme B S hS).map f)] :
    IsIso (schemeStructureUnit ((toScheme B S hS).map f)) ↔
      IsIso (structureUnit (schemeSpaceMap f)) := by
  refine (isIso_comp_right_iff _ _).trans <|
    (isIso_unit_app_iff_isIso_unit_app_schemeAssociated f _
      (Scheme.Modules.isQuasicoherent_homology_structureSheaf _)).trans <|
    Iff.trans ?_ (isIso_comp_right_iff _ _).symm
  exact NatTrans.isIso_app_iff_of_iso _ (schemeAssociatedStructureIso X)

/-! ### Supports -/

/-- An object `E` of `D_qc(X_Zar)` is zero if and only if `Lε_X^*E` is. -/
theorem isZero_schemeAssociated_obj_iff (X : BigFppfOver B S hS)
    (E : DerivedCategory ((toScheme B S hS).obj X).Modules)
    (hE : DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj X) E) :
    IsZero ((schemeAssociated X).obj E) ↔ IsZero E :=
  isZero_obj_iff_of_isEquivalenceOn (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit X).1 hE

/-- **Lemma 2.5** (`lem:sites-comparison`), (3), supports: let `Z ⊆ |X|` be closed, with open
complement `U`. An object `E` of `D_qc(X_Zar)` vanishes on `U` if and only if `Lε_X^*E` is
supported in `Z`. The points of the scheme and of the algebraic space are identified by AxiomMath's
`schemePointsHomeomorph`.

Source statement: "In particular, for a closed subset $T \subseteq |X|$, an object $E$ of
$D_{\operatorname{qc}}(X_{\textrm{Zar}})$ vanishes on $X \setminus T$ if, and only if,
$\mathbf{L}\varepsilon_X^\ast E$ is supported in $T$." -/
@[paper Lan26m "lem:sites-comparison-morphisms" "(supports)"]
theorem isZero_derivedPullback_iff_supp_subset (U : ((toScheme B S hS).obj X).Opens)
    (E : DerivedCategory ((toScheme B S hS).obj X).Modules)
    (hE : DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj X) E) :
    IsZero ((Scheme.Modules.derivedPullback U.ι).obj E) ↔
      supp (schemeSpace X) ((schemeAssociated X).obj E) ⊆
        schemePointsHomeomorph B S hS X ⁻¹' (U : Set ((toScheme B S hS).obj X))ᶜ := by
  let j := schemeSpaceMap (opensObjectι B S hS X U)
  have hj : IsOpenImmersion B S hS j.hom :=
    presheaf_yoneda_map_of_inverseImage B S hS inferInstance _
      (inferInstanceAs (_root_.AlgebraicGeometry.IsOpenImmersion U.ι))
  have hr : Set.range (pointsMap B S hS _ j.hom) =
      (schemePointsHomeomorph B S hS X ⁻¹' (U : Set ((toScheme B S hS).obj X))ᶜ)ᶜ := by
    ext x
    refine (mem_range_pointsMap_yoneda_map_iff B S hS (opensObjectι B S hS X U) x).trans ?_
    rw [Set.preimage_compl, compl_compl]
    exact Set.ext_iff.1 U.range_ι _
  refine Iff.trans ?_ ((cohomologySupportedOn_iff_isZero_pull j hj hr _).symm.trans
    (cohomologySupportedOn_iff_supp_subset _ _ _))
  refine Iff.trans ?_ ((schemeAssociatedPullIso (opensObjectι B S hS X U)).app E).isZero_iff.symm
  exact (isZero_schemeAssociated_obj_iff (opensObject B S hS X U) _
    (isQCohAll_dpull U.ι hE)).symm

end DCAG.AlgebraicSpace
