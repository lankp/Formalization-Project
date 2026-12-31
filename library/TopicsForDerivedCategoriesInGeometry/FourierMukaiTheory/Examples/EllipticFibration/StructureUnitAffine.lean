/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.HigherDirectImageAffineBase
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SingleCounitCompatibleOfAffine
public import Preliminaries.Categories.Adjunction.UnitIso
public import Preliminaries.CohomologyOnSites.DerivedPushforward.MorphismsToDirectImageOfKInjective
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleAcyclic
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.EndGlobalFunctions
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FibreExtVanishing
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.StructureCone
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Characterizations

/-!
# The unit `𝒪 ⟶ Rg_*𝒪` over an affine base

Let `π : W ⟶ U₀` be a morphism of schemes in the big fppf site with `U₀` affine, and
`g : h_W ⟶ h_{U₀}` the associated morphism of algebraic spaces, quasi-compact and
quasi-separated.  If `Γ(U₀, 𝒪) ⟶ Γ(W, 𝒪)` is an isomorphism and `H^q(W, 𝒪_W) = 0` for `q > 0`,
then the unit `𝒪_{U₀} ⟶ Rg_*𝒪_W` is an isomorphism.

## Main results

* `DCAG.Examples.isZero_rightDerived_globalSectionsAb_unit`: the cohomology of the
  structure sheaf of `h_W` on the small étale site vanishes in a degree in which the cohomology of
  `𝒪_W` on the scheme `W` does.
* `DCAG.Examples.isIso_structureUnit_of_isPullback`: flat base change of the statement
  that the unit is an isomorphism.
* `DCAG.Examples.isIso_structureUnit_of_isZero_rightDerived`: the unit is an isomorphism
  if `𝒪_Y ⟶ g_*𝒪_X` is and the higher direct images of `𝒪_X` vanish.
* `DCAG.Examples.isIso_structureUnit_schemeSpaceMap`: the unit over an affine scheme.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01XJ, 01XK, 03DW, 03DX, 03M9, 08EX.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
  AlgebraicGeometry.Space
open DCAG.Cohomology
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)

namespace DCAG.Examples

open DCAG.AlgebraicSpace DCAG.Examples.Elliptic DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 6000] hasInjectiveResolutions_modules
attribute [local instance] abelianRepresentedStructureRingSheafAlong
  enoughInjectives_representedModules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Cohomology of the structure sheaf -/

/-- **The cohomology of `𝒪` on the small étale site of a scheme** [Stacks, Tags 03DW and 03DX]: let
`W` be the scheme underlying an object `U` of the big fppf site.  If `H^q(W, 𝒪_W) = 0` for the
Zariski topology, then `H^q(h_U, 𝒪) = 0` on the small étale site of the algebraic space `h_U`. -/
theorem isZero_rightDerived_globalSectionsAb_unit (U : BigFppfOver B S hS) (q : ℕ)
    (h : IsZero (((DCAG.Cohomology.sectionsFunctor ((BigFppfOver.toScheme B S hS).obj U)
      ⊤).rightDerived q).obj
        (SheafOfModules.unit ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf))) :
    IsZero (((globalSectionsAb B S hS (schemeSpace U)).rightDerived q).obj
      (SheafOfModules.unit _)) := by
  let T := (BigFppfOver.toScheme B S hS).obj U
  rw [isZero_rightDerived_globalSectionsAb_iff]
  refine IsZero.of_iso ?_ (Functor.mapIso _ (representedModuleOfUnitIso B S hS U)).symm
  have h1 := ((ModuleCat.uliftFunctor.{u + 1} Γ(T, ⊤)).map_isZero
    ((ModuleCat.restrictScalars.{u} (RingHom.id Γ(T, ⊤))).map_isZero h)).of_iso
      (representedCohomologyAssociatedModuleIsoAlong B S hS U Γ(T, ⊤)
        (representedGlobalSectionsRingEquiv U).symm.toRingHom (RingHom.id _)
        (representedGlobalSectionsRingEquiv_compat U) (SheafOfModules.unit T.ringCatSheaf)
        (DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit _) q)
  rw [ModuleCat.isZero_iff_subsingleton] at h1 ⊢
  exact h1

/-! ### The unit and the direct images of the structure sheaf -/

/-- **Flat base change of the unit**: consider a cartesian square of algebraic spaces with
`f : X ⟶ Y` quasi-compact and quasi-separated and `g : Y' ⟶ Y` flat.  If `𝒪_Y ⟶ Rf_*𝒪_X` is an
isomorphism, then so is `𝒪_{Y'} ⟶ Rf'_*𝒪_{X'}` for the base change `f'` of `f`. -/
theorem isIso_structureUnit_of_isPullback {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y}
    {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
    (hqc : IsQuasiCompact B S hS f.hom) (hqs : IsQuasiSeparated B S hS f.hom)
    (hg : IsFlat B S hS g.hom) (h : IsIso (structureUnit f)) : IsIso (structureUnit f') := by
  obtain ⟨e⟩ := nonempty_pull_structureCone_iso sq hqc hqs
    (torIndependent_of_isFlat_left g f hg).symm
  have hz := (Triangle.isZero₃_iff_isIso₁ _ (mk_structureUnit_distinguished f)).2 h
  exact (Triangle.isZero₃_iff_isIso₁ _ (mk_structureUnit_distinguished f')).1
    (((pull g).map_isZero hz).of_iso e.symm)

/-- The canonical morphism `g^*𝒪_Y ⟶ 𝒪_X` is an isomorphism. -/
theorem isIso_pullbackUnitStructureMap {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y) :
    IsIso (RingedToposHom.pullbackUnitStructureMap (smallEtaleRingedToposHom B S hS g)) := by
  let ν := DCAG.Sheaves.RingedToposModules.pullbackModulesObjUnitIso
    (smallEtaleRingedToposHom B S hS g).toModulesHom
  have h : IsIso (ν.hom ≫ RingedToposHom.pullbackUnitStructureMap
      (smallEtaleRingedToposHom B S hS g)) :=
    (RingedToposHom.pullbackModulesObjUnitIso_hom_comp_pullbackUnitStructureMap
      (smallEtaleRingedToposHom B S hS g)).symm ▸ IsIso.id _
  exact IsIso.of_isIso_comp_left ν.hom _

/-- If the higher direct images of `M` vanish, then the canonical morphism
`(g_*M)[0] ⟶ Rg_*(M[0])` is an isomorphism. -/
theorem isIso_modulePushforwardSingleToDerived_app {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y)
    (M : Space.Modules.{u, u} B S hS X.1 X.2)
    (h : ∀ q : ℕ, 0 < q → IsZero (((modulePushforward B S hS g).rightDerived q).obj M)) :
    IsIso ((modulePushforwardSingleToDerived B S hS g).app M) := by
  have : PreservesFiniteLimits (modulePushforward B S hS g) :=
    have : PreservesLimitsOfSize.{0, 0} (modulePushforward B S hS g) :=
      (modulePullbackAdjunction B S hS g).rightAdjoint_preservesLimits
    inferInstance
  have := enoughInjectives_modules B S hS X.1 X.2
  have := modulePushforward_additive B S hS g
  let _ := Functor.IsRightDerivedFunctor.commShift (derivedModulePushforward B S hS g)
    (derivedModulePushforwardUnit B S hS g)
    (HomotopyCategory.quasiIso (Space.Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) ℤ
  have : (derivedModulePushforward B S hS g).IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated
      (modulePushforward B S hS g) _ (derivedModulePushforwardUnit B S hS g)
  have e := NatTrans.congr_app (modulePushforwardSingleToRightDerived_eq_singleUnit B S hS g _
    (derivedModulePushforwardUnit B S hS g)) M
  refine IsIso.of_eq e ?_
  exact DCAG.DerivedFunctor.isIso_singleUnit_app (modulePushforward B S hS g) _ _
    (fun N ↦ isGE_rightDerived_modulePushforward_obj_singleFunctor B S hS g _
      (derivedModulePushforwardUnit B S hS g) N)
    (exists_quasiIso_isKInjective_modules B S hS X.1 X.2) M h

/-- The composite `𝒪_Y[0] ⟶ (g_*𝒪_X)[0] ⟶ Rg_*(𝒪_X[0])` of the structure map of `g` and the
canonical morphism has an invertible transpose `Lg^*(𝒪_Y[0]) ⟶ 𝒪_X[0]`: by AxiomMath's
`DCAG.DerivedSingleCounit.exists_single_counit_comparison_of_singleUnit` it is the comparison
`Lg^*(𝒪_Y[0]) ⟶ (g^*𝒪_Y)[0]`, an isomorphism because `𝒪_Y[0]` is K-flat, followed by an
isomorphism. -/
theorem isIso_pull_map_structureMap_comp_counit {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y) :
    IsIso ((pull g).map (𝟙 _ ≫ ((DerivedCategory.singleFunctor _ 0).map
      (RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS g)) ≫
        (smallEtaleToposPushforwardSingleUnit B S hS g).app (SheafOfModules.unit _)) ≫ 𝟙 _) ≫
          (pullPushAdj g).counit.app (structureObj X)) := by
  obtain ⟨v, hv⟩ := DCAG.DerivedSingleCounit.exists_single_counit_comparison_of_singleUnit
    (smallEtaleRingedToposHom B S hS g).pushforwardModules
    (smallEtaleRingedToposHom B S hS g).pushforwardModules rfl
    (smallEtaleRingedToposHom B S hS g).toModulesHom.pullbackModules
    (smallEtaleRingedToposHom B S hS g).toModulesHom.pullbackModules
    (RingedToposHom.pullbackModules_additive (smallEtaleRingedToposHom B S hS g))
    (RingedToposHom.pullbackModules_additive (smallEtaleRingedToposHom B S hS g))
    (RingedToposHom.pullbackAdjPushforwardModules (smallEtaleRingedToposHom B S hS g))
    (RingedToposHom.pullbackAdjPushforwardModules (smallEtaleRingedToposHom B S hS g))
    (smallEtaleDerivedModulePullback B S hS g)
    (derivedPushforward (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS g))
    (smallEtaleDerivedModuleAdjunction B S hS g) _
    (smallEtaleDerivedModulePullbackComparison B S hS g)
    (smallEtaleDerivedModuleAdjunction_counit_fac B S hS g)
    (RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS g))
    (isIso_pullbackUnitStructureMap g) (𝟙 _) rfl (𝟙 _) rfl
    ((DerivedCategory.singleFunctor _ 0).map
      (RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS g)) ≫
        (smallEtaleToposPushforwardSingleUnit B S hS g).app (SheafOfModules.unit _))
    _ (𝟙 _) ((smallEtaleToposPushforwardSingleUnit B S hS g).app (SheafOfModules.unit _))
    (congrArg (_ ≫ ·) (Category.id_comp _).symm) rfl (by simp) rfl
  have hc := LerayOfToposHom.isIso_derivedPullbackComparison_app_single_unit
    (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposHom B S hS g)
  rw [pullPushAdj_eq]
  refine IsIso.of_eq hv ?_
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _) (@IsIso.comp_isIso _ _ _ _ _ _ _
    (@IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _) (@IsIso.comp_isIso _ _ _ _ _ _ _ hc
      (NatIso.hom_app_isIso _ _))) (Iso.isIso_hom v))

/-- If the higher direct images of `𝒪_X` vanish, then `(g_*𝒪_X)[0] ⟶ Rg_*(𝒪_X[0])` is an
isomorphism, for the direct image of the morphism of small étale ringed topoi of `g`. -/
theorem isIso_smallEtaleToposPushforwardSingleUnit_app_unit {X Y : AlgebraicSpaces B S hS}
    (g : X ⟶ Y) (h : ∀ q : ℕ, 0 < q → IsZero (((modulePushforward B S hS g).rightDerived q).obj
      (SheafOfModules.unit _))) :
    IsIso ((smallEtaleToposPushforwardSingleUnit B S hS g).app (SheafOfModules.unit _)) :=
  have e := NatTrans.congr_app
    (smallEtaleToposPushforwardSingleUnit_eq_comp_modulePushforwardSingleToDerived B S hS g)
      (SheafOfModules.unit _)
  IsIso.of_eq (e.trans (NatTrans.comp_app _ _ _)) (IsIso.comp_isIso' (NatIso.hom_app_isIso _ _)
    (isIso_modulePushforwardSingleToDerived_app g _ h))

/-- **The unit from the direct images**: let `g : X ⟶ Y` be a morphism of algebraic spaces such that
`𝒪_Y ⟶ g_*𝒪_X` is an isomorphism and `R^q g_*𝒪_X = 0` for `q > 0`.  Then `𝒪_Y ⟶ Rg_*𝒪_X` is an
isomorphism. -/
theorem isIso_structureUnit_of_isZero_rightDerived {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y)
    (h0 : IsIso (RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS g)))
    (h : ∀ q : ℕ, 0 < q → IsZero (((modulePushforward B S hS g).rightDerived q).obj
      (SheafOfModules.unit _))) :
    IsIso (structureUnit g) := by
  have h2 := isIso_smallEtaleToposPushforwardSingleUnit_app_unit g h
  have hx : IsIso ((DerivedCategory.singleFunctor _ 0).map
      (RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS g)) ≫
        (smallEtaleToposPushforwardSingleUnit B S hS g).app (SheafOfModules.unit _)) :=
    IsIso.comp_isIso' (Functor.map_isIso _ _) h2
  rw [IntegralTransform.Elliptic.structureUnit_eq]
  exact (pullPushAdj g).isIso_unit_app_comp_map_of_isIso _
    (IsIso.comp_isIso' (IsIso.id _) (IsIso.comp_isIso' hx (IsIso.id _)))
    (isIso_pull_map_structureMap_comp_counit g) (pullStructureIso g)

/-! ### The unit over an affine scheme -/

/-- **Functions on an affine base**: let `π : W ⟶ U₀` be a morphism of schemes in the site with `U₀`
affine, whose associated morphism `g` of algebraic spaces is quasi-compact and quasi-separated.  If
`Γ(U₀, 𝒪) ⟶ Γ(W, 𝒪)` is an isomorphism, then so is `𝒪_{U₀} ⟶ g_*𝒪_W`, a morphism of quasi-coherent
modules [Stacks, Tag 03M9]. -/
theorem isIso_unitStructureMap_schemeSpaceMap {U₀ W : BigFppfOver B S hS} (π : W ⟶ U₀)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U₀))
    (hqc : IsQuasiCompact B S hS (schemeSpaceMap π).hom)
    (hqs : IsQuasiSeparated B S hS (schemeSpaceMap π).hom)
    (h : IsIso ((BigFppfOver.toScheme B S hS).map π).appTop) :
    IsIso (RingedToposHom.unitStructureMap
      (smallEtaleRingedToposHom B S hS (schemeSpaceMap π))) := by
  have hb := ConcreteCategory.bijective_of_isIso ((BigFppfOver.toScheme B S hS).map π).appTop
  have hf : Function.Bijective ((smallEtaleRingedToposHom B S hS (schemeSpaceMap π)).fSharp.hom.app
      (op (idEtaleChart B S hS U₀))).hom :=
    ⟨injective_fSharp_app_schemeSpaceMap π hb.1, surjective_fSharp_app_schemeSpaceMap π hb.2⟩
  refine isIso_of_bijective_app_of_isTerminal _ (_root_.SheafOfModules.isQuasicoherentOnSite_unit _)
    ?_
    (isTerminalIdEtaleChart B S hS U₀) hU ?_
  · exact (pushforwardModules_eq_modulePushforward B S hS (schemeSpaceMap π)).symm ▸
      isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS (schemeSpaceMap π) hqc hqs _
        (_root_.SheafOfModules.isQuasicoherentOnSite_unit _)
  · have e := RingedToposHom.unitStructureMap_val_app
      (smallEtaleRingedToposHom B S hS (schemeSpaceMap π)) (op (idEtaleChart B S hS U₀))
    exact ⟨fun a b hab ↦ hf.1 ((e a).symm.trans (hab.trans (e b))), fun y ↦
      (hf.2 y).imp fun a ha ↦ (e a).trans ha⟩

/-- **The unit `𝒪 ⟶ Rg_*𝒪` over an affine scheme**: let `π : W ⟶ U₀` be a morphism of schemes in the
site with `U₀` affine, whose associated morphism `g` of algebraic spaces is quasi-compact and
quasi-separated.  If `Γ(U₀, 𝒪) ⟶ Γ(W, 𝒪)` is an isomorphism and `H^q(W, 𝒪_W) = 0` for `q > 0`, then
`𝒪_{U₀} ⟶ Rg_*𝒪_W` is an isomorphism [Stacks, Tags 01XJ and 01XK]: `R^q g_*𝒪_W` is
quasi-coherent with global sections `H^q(W, 𝒪_W)`. -/
theorem isIso_structureUnit_schemeSpaceMap {U₀ W : BigFppfOver B S hS} (π : W ⟶ U₀)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U₀))
    (hqc : IsQuasiCompact B S hS (schemeSpaceMap π).hom)
    (hqs : IsQuasiSeparated B S hS (schemeSpaceMap π).hom)
    (h0 : IsIso ((BigFppfOver.toScheme B S hS).map π).appTop)
    (h : ∀ q : ℕ, 0 < q → IsZero (((DCAG.Cohomology.sectionsFunctor
      ((BigFppfOver.toScheme B S hS).obj W) ⊤).rightDerived q).obj
        (SheafOfModules.unit ((BigFppfOver.toScheme B S hS).obj W).ringCatSheaf))) :
    IsIso (structureUnit (schemeSpaceMap π)) :=
  isIso_structureUnit_of_isZero_rightDerived _
    (isIso_unitStructureMap_schemeSpaceMap π hU hqc hqs h0)
    fun q hq ↦ isZero_rightDerived_modulePushforward_of_isZero_globalSectionsAb B S hS _
      (isAffineSpace_yoneda B S hS U₀ hU) hqc hqs _
        (_root_.SheafOfModules.isQuasicoherentOnSite_unit _) q
        (isZero_rightDerived_globalSectionsAb_unit W q (h q hq))

end DCAG.Examples
