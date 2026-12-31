/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FormalFunctionsGeometricStalk
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.BaseRingTensorModuleFlat
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ProperFlatStein.StructureMapBridge
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.DerivedGlobalSections
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.StructureUnit
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.StructureUnitAffine

/-!
# The unit at the structure sheaf over an affine base

Let `q : W ⟶ Spec A` be a proper morphism from an algebraic space to an affine scheme.  The unit
`𝒪_{Spec A} ⟶ Rq_*𝒪_W` is an isomorphism if and only if the ring map `A ⟶ Γ(W, 𝒪_W)` is bijective
and `H^i(W, 𝒪_W) = 0` for all `i > 0`.

The affine scheme `Spec A` is an affine object `U` of the big fppf site with `A = Γ(U, 𝒪_U)`, the
ring map `A ⟶ Γ(W, 𝒪_W)` is AxiomMath's `globalFunctionsOfMap q`, and `H^i(W, 𝒪_W)` is
`Hom(𝒪_W, 𝒪_W[i])`.

## Main results

* `DCAG.DirectImageLocalization.isIso_structureMap_iff_bijective_globalFunctionsOfMap`:
  `𝒪_{Spec A} ⟶ q_*𝒪_W` is an isomorphism if and only if `A ⟶ Γ(W, 𝒪_W)` is bijective.
* `DCAG.DirectImageLocalization.isZero_moduleHigherPushforward_iff_subsingleton`:
  `R^i q_*𝒪_W = 0` if and only if `H^i(W, 𝒪_W) = 0`.
* `DCAG.DirectImageLocalization.isStructureUnitIso_iff_bijective_globalFunctionsOfMap`: the
  criterion.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 6.3.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03G8 and 03M9.

## Tags

derived direct image, structure sheaf, global functions, cohomology, affine scheme
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- The ring map `Γ(U, 𝒪) ⟶ Γ(W, 𝒪_W)` is AxiomMath's comparison `terminalChartPullback` at the
identity chart of `U`. -/
private theorem globalFunctionsOfMap_eq_terminalChartPullback (q : W ⟶ Affine.space U) (h)
    (r : Γ((toScheme B S hS).obj U, ⊤)) :
    globalFunctionsOfMap q r = terminalChartPullback B S hS q (idEtaleChart B S hS U) h r := by
  have e : globalFunctionsYonedaRingEquiv B S hS U ((reprGlobalFunctionsEquiv B S hS U).symm r) =
      r := (reprGlobalFunctionsEquiv B S hS U).apply_symm_apply r
  exact (congrArg (fun k ↦ k r) (pullbackToGlobalFunctions_eq B S hS W U q)).trans
    ((globalFunctionsMap_eq_terminalChartPullback B S hS U q h _).trans (congrArg _ e))

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- If `Γ(U, 𝒪) ⟶ Γ(W, 𝒪_W)` is bijective, then so is `q^♯ : 𝒪_U ⟶ q_*𝒪_W` on the sections over the
identity chart of `U`. -/
private theorem bijective_fSharp_app_idEtaleChart (q : W ⟶ Affine.space U)
    (h : Function.Bijective (globalFunctionsOfMap q)) :
    Function.Bijective ((smallEtaleRingedToposHom B S hS q).fSharp.hom.app
      (op (idEtaleChart B S hS U))).hom := by
  have hV := Examples.isIso_comparisonFunctor_obj_idEtaleChart U
  have hb : Function.Bijective (terminalChartPullback B S hS q (idEtaleChart B S hS U) hV) :=
    (funext (globalFunctionsOfMap_eq_terminalChartPullback q hV) :
      ⇑(globalFunctionsOfMap q) = _) ▸ h
  exact ⟨Examples.injective_fSharp_app B S hS q _
      (Examples.injective_structureMapApp_of_injective B S hS q _ hV hb.1),
    Examples.surjective_fSharp_app B S hS q _
      (Examples.surjective_structureMapApp_of_surjective B S hS q _ hV hb.2)⟩

/-- Let `q : W ⟶ Spec A` be a quasi-compact and quasi-separated morphism.  Then
`𝒪_{Spec A} ⟶ q_*𝒪_W` is an isomorphism if and only if the ring map `A ⟶ Γ(W, 𝒪_W)` is bijective:
both modules are quasi-coherent, and on global sections the morphism is the ring map. -/
theorem isIso_structureMap_iff_bijective_globalFunctionsOfMap (q : W ⟶ Affine.space U)
    (hqc : IsQuasiCompact B S hS q.hom) (hqs : IsQuasiSeparated B S hS q.hom) :
    IsIso (structureMap q) ↔ Function.Bijective (globalFunctionsOfMap q) := by
  have := NatIso.hom_app_isIso (pushforwardModulesIsoModulePushforward B S hS q)
    (SheafOfModules.unit _)
  refine (isIso_comp_right_iff _ _).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ProperFlatStein.bijective_pullbackToGlobalFunctions_of_bijective_fSharp_app B S hS q
      (fun V ↦ ?_) U (𝟙 _) (presheaf_yoneda_map_id_etale B S hS U) W.2 (𝟙 _) q.hom
      (IsPullback.of_horiz_isIso ⟨by simp⟩)
    have hb := ConcreteCategory.bijective_of_isIso
      ((_root_.SheafOfModules.evaluation _ (op V)).map
        (RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS q)))
    have e := RingedToposHom.unitStructureMap_val_app (smallEtaleRingedToposHom B S hS q) (op V)
    exact ⟨fun a b hab ↦ hb.1 ((e a).trans (hab.trans (e b).symm)), fun y ↦
      (hb.2 y).imp fun a ha ↦ (e a).symm.trans ha⟩
  · have hf := bijective_fSharp_app_idEtaleChart q h
    refine isIso_of_bijective_app_of_isTerminal _
      (_root_.SheafOfModules.isQuasicoherentOnSite_unit _) ?_
      (isTerminalIdEtaleChart B S hS U) ‹_› ?_
    · exact (pushforwardModules_eq_modulePushforward B S hS q).symm ▸
        isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS q hqc hqs _
          (_root_.SheafOfModules.isQuasicoherentOnSite_unit _)
    · have e := RingedToposHom.unitStructureMap_val_app (smallEtaleRingedToposHom B S hS q)
        (op (idEtaleChart B S hS U))
      exact ⟨fun a b hab ↦ hf.1 ((e a).symm.trans (hab.trans (e b))), fun y ↦
        (hf.2 y).imp fun a ha ↦ (e a).trans ha⟩

/-- The module `R^i f_*F` is the cohomology of `Rf_*F`. -/
private def moduleHigherPushforwardIso {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (F : Space.Modules.{u, u} B S hS Y.1 Y.2) (i : ℕ) :
    moduleHigherPushforward B S hS f F i ≅ (DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS X.1 X.2) i).obj
        ((push f).obj ((DerivedCategory.singleFunctor _ 0).obj F)) :=
  (homologyDerivedModulePushforwardSingleIso B S hS f F 0 i i (sub_zero _)).symm ≪≫
    (DerivedCategory.homologyFunctor _ _).mapIso
      ((smallEtaleDerivedModulePushforwardIso B S hS f).app _).symm

/-- Let `q : W ⟶ Spec A` be a quasi-compact and quasi-separated morphism.  Then `R^i q_*𝒪_W = 0`
if and only if `H^i(W, 𝒪_W) = 0`: the module `R^i q_*𝒪_W` is quasi-coherent with global sections
`H^i(W, 𝒪_W)`. -/
theorem isZero_moduleHigherPushforward_iff_subsingleton (q : W ⟶ Affine.space U)
    (hqc : IsQuasiCompact B S hS q.hom) (hqs : IsQuasiSeparated B S hS q.hom) (i : ℕ) :
    IsZero (moduleHigherPushforward B S hS q (SheafOfModules.unit _) i) ↔
      Subsingleton (structureObj W ⟶ (structureObj W)⟦(i : ℤ)⟧) := by
  obtain ⟨⟨e⟩, h⟩ := Affine.nonempty_push_iso_and_cohomology_iso U q hqc hqs (structureObj W)
    (Dqc_structureObj W)
  obtain ⟨⟨φ⟩, ⟨ψ⟩⟩ := h i
  obtain ⟨-, -, -, ⟨χ⟩⟩ := Affine.nonempty_homology_iso U e i
  refine (moduleHigherPushforwardIso q _ i).isZero_iff.trans
    (Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ φ.toEquiv.subsingleton_congr.symm)
  · exact ModuleCat.subsingleton_of_isZero ((Affine.sections U).map_isZero h)
  · have := h
    exact ((Affine.associated U).map_isZero
      (ψ.isZero_iff.2 (ModuleCat.isZero_of_subsingleton _))).of_iso χ

/-- **Lemma 6.3** (`lem:ascent-global`): a proper morphism `q : W ⟶ Spec A` satisfies
`𝒪_{Spec A} ≅ Rq_*𝒪_W` if and only if the ring map `A ⟶ Γ(W, 𝒪_W)` is bijective and
`H^i(W, 𝒪_W) = Hom(𝒪_W, 𝒪_W[i])` vanishes for all `i > 0`.

Source statement: Let $A$ be a Noetherian ring and $q\colon W \to \operatorname{Spec}(A)$ be a
proper morphism of algebraic spaces.  Then $q$ satisfies
$\mathcal{O}_{\operatorname{Spec}(A)} \cong \mathbf{R}q_\ast\mathcal{O}_W$ if, and only if, the
ring map $A \to \Gamma(W,\mathcal{O}_W)$ is bijective and $H^i(W,\mathcal{O}_W) = 0$ for all
$i > 0$.

It holds for every ring `A`. -/
@[paper Lan26m "lem:ascent-global"]
theorem isStructureUnitIso_iff_bijective_globalFunctionsOfMap (q : W ⟶ Affine.space U)
    (hq : IsProperHom q) :
    IsStructureUnitIso q ↔ Function.Bijective (globalFunctionsOfMap q) ∧
      ∀ i : ℤ, 0 < i → Subsingleton (structureObj W ⟶ (structureObj W)⟦i⟧) := by
  have hqc := isQuasiCompact_of_isProper hq
  have hqs := isQuasiSeparated_of_isProper hq
  have h (i : ℕ) := isZero_moduleHigherPushforward_iff_subsingleton q hqc hqs i
  refine (isStructureUnitIso_iff q).trans (and_congr
    (isIso_structureMap_iff_bijective_globalFunctionsOfMap q hqc hqs) ⟨fun H i hi ↦ ?_,
      fun H i hi ↦ (h i).2 (H i (by exact_mod_cast hi))⟩)
  lift i to ℕ using hi.le
  exact (h i).1 (H i (by exact_mod_cast hi))

end DCAG.DirectImageLocalization
