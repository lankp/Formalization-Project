/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleAffineBaseChangeIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAllPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentGenericFreeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FlatModuleChartDiagramSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineBijective
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Mathlib.RingTheory.Localization.BaseChange
public import SchemeTheory.MoreOnFlatness.FlatteningStratification.AffineFlatness

/-!
# The counit of modules along a localization of affine schemes

Let `f : X ⟶ Y` be a morphism of algebraic spaces isomorphic to a morphism of affine schemes
`Spec N⁻¹A ⟶ Spec A` induced by a localization of rings.  For a quasi-coherent `𝒪_X`-module `F`
with module of sections `M`, the counit `f^*f_*F ⟶ F` is on sections the map `N⁻¹A ⊗_A M ⟶ M`,
which is an isomorphism because `M` is a module over the localization `N⁻¹A`.

## Main results

* `MilnorPatching.isBaseChangeAlong_of_isLocalization`: a bijective map from an `A`-module onto an
  `N⁻¹A`-module is a base change along `A ⟶ N⁻¹A`.
* `AlgebraicGeometry.Space.isIso_of_bijective_app_of_isIso_hom`: a morphism of quasi-coherent
  modules on an affine scheme which is bijective on global sections is an isomorphism.
* `AlgebraicGeometry.Space.isIso_modulePullbackAdjunction_counit_app_of_isLocalization`: the counit
  is an isomorphism at a quasi-coherent module.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

/-- **A module over a localization is its own localization**: if `φ : R ⟶ S` is the localization of
`R` at `N`, a bijective `φ`-semilinear map from an `R`-module onto an `S`-module exhibits the target
as the base change of the source (Mathlib's `isLocalizedModule_id`). -/
theorem MilnorPatching.isBaseChangeAlong_of_isLocalization {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (N : Submonoid R) (hφ : @IsLocalization R _ N S _ φ.toAlgebra)
    {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M']
    (f : M →ₛₗ[φ] M') (hf : Function.Bijective f) : MilnorPatching.IsBaseChangeAlong φ f := by
  rw [MilnorPatching.isBaseChangeAlong_iff_isBaseChange]
  let := φ.toAlgebra
  let : Module R M' := Module.compHom M' φ
  have : IsScalarTower R S M' := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let e : M ≃ₗ[R] M' := LinearEquiv.ofBijective (MilnorPatching.semilinearToLinear φ f) hf
  have := isLocalizedModule_id N M' S
  exact (isLocalizedModule_iff_isBaseChange N S _).1
    (inferInstanceAs (IsLocalizedModule N ((LinearMap.id : M' →ₗ[R] M') ∘ₗ e.toLinearMap)))

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **A morphism of quasi-coherent modules on an affine scheme is an isomorphism if it is bijective
on global sections.**  The affine scheme is given as an étale chart `U` of the algebraic space `X`
whose structure map to `X` is an isomorphism. -/
theorem isIso_of_bijective_app_of_isIso_hom {X : AlgebraicSpaces B S hS}
    {M N : Modules.{u, u} B S hS X.1 X.2} (hM : M.IsQuasicoherentOnSite)
    (hN : N.IsQuasicoherentOnSite) (φ : M ⟶ N) (U : SmallEtale B S hS X.1)
    (hU : IsAffine (chartScheme U)) [IsIso U.1.hom]
    (h : Function.Bijective (φ.val.app (op U)).hom) : IsIso φ := by
  refine SmallEtale.isIso_of_bijective_app_of_isAffineChart B S hS X.1 X.2 φ fun V hV ↦ ?_
  let g : V ⟶ U := ObjectProperty.homMk (CostructuredArrow.homMk
    (yoneda.preimage (V.1.hom ≫ inv U.1.hom)) (by simp))
  let := chartAlgebra (hF := X.2) g
  let := chartSectionsModule M g
  have := chartSections_isScalarTower M g
  let := chartSectionsModule N g
  have := chartSections_isScalarTower N g
  have h₁ := isBaseChange_chartRestrictLinear M
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.1 X.2 M hM) hU hV g
  have h₂ := isBaseChange_chartRestrictLinear N
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.1 X.2 N hN) hU hV g
  let e := LinearEquiv.ofBijective (φ.val.app (op U)).hom h
  let e' := h₁.equiv.symm ≪≫ₗ (e.baseChange _ (chartRing B S hS X.1 X.2 V) _ _) ≪≫ₗ h₂.equiv
  have he : e'.toLinearMap = (φ.val.app (op V)).hom := by
    refine h₁.algHom_ext _ _ fun m ↦ ?_
    have hm : e' (chartRestrictLinear M g m) = chartRestrictLinear N g (e m) := by
      simp [e', h₁.equiv_symm_apply, h₂.equiv_tmul]
    exact hm.trans (PresheafOfModules.naturality_apply φ.val g.op m).symm
  exact he ▸ e'.bijective

/-- **The counit of modules along a localization of affine schemes.**  Let `f : X ⟶ Y` be a
morphism of algebraic spaces and `d` a commutative square of affine étale charts of `X` and `Y` such
that `𝒪_Y(V) ⟶ 𝒪_X(U)` is a localization of rings, the chart `U ⟶ X` is an isomorphism, and the
sections over `V` of a direct image `f_*F` are those of `F` over `U`.  Then `f^*f_*F ⟶ F` is an
isomorphism for `F` quasi-coherent with `f_*F` quasi-coherent. -/
theorem isIso_modulePullbackAdjunction_counit_app_of_isLocalization {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (d : ChartDiagram B S hS X.1 Y.1 f.hom) (hU : IsAffine (chartScheme d.U))
    (hV : IsAffine (chartScheme d.V)) [IsIso d.U.1.hom]
    (N : Submonoid (chartRing B S hS Y.1 Y.2 d.V))
    (hd : @IsLocalization _ _ N (chartRing B S hS X.1 X.2 d.U) _
      (chartDiagramRestrict B S hS f d).toAlgebra)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)
    (hF' : ((modulePushforward B S hS f).obj F).IsQuasicoherentOnSite)
    (hp : Function.Bijective (modulePushforwardCounitApp B S hS f F d)) :
    IsIso ((modulePullbackAdjunction B S hS f).counit.app F) := by
  have h₁ := isBaseChangeAlong_modulePullbackChartSectionₛₗ B S hS f _ hF' d hU hV
  have h₂ := MilnorPatching.isBaseChangeAlong_of_isLocalization _ N hd
    (modulePushforwardCounitAppₛₗ B S hS f F d) hp
  refine isIso_of_bijective_app_of_isIso_hom
    (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS f _ hF') hF _ d.U hU ?_
  exact h₁.bijective_of_comp h₂ (((modulePullbackAdjunction B S hS f).counit.app F).val.app
    (op d.U)).hom fun m ↦ counit_app_modulePullbackChartSection B S hS f F d m

end AlgebraicGeometry.Space
