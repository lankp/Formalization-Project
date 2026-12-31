/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDerivedModulePushforwardSingle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.BaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.InvertibleModule
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectImage
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorDegreeZero
public import SchemeTheory.PicardSchemesOfCurves.Group

/-!
# The derived direct image of a quasi-coherent module along an affine morphism

Let `f : X ⟶ Y` be an affine morphism of algebraic spaces and `M` a quasi-coherent module on `X`.
The canonical morphism `(f_* M)[0] ⟶ Rf_* (M[0])` is an isomorphism.

## Main definitions

* `AlgebraicGeometry.Space.modulePushforwardSingleToDerived`: the morphism `(f_* M)[0] ⟶ Rf_*
  (M[0])`.
* `AlgebraicGeometry.Space.derivedModulePushforwardSingleIsoOfIsAffineHom`: the isomorphism
  `Rf_* (M[0]) ≅ (f_* M)[0]` for affine `f` and quasi-coherent `M`.
* `AlgebraicGeometry.Space.derivedModulePushforwardStructureModuleIso`: the isomorphism
  `Rf_* 𝒪_X ≅ f_* 𝒪_X` for affine `f`.

## References

* [Stacks Project, Tag 073H](https://stacks.math.columbia.edu/tag/073H)
* [Stacks Project, Tag 08IJ](https://stacks.math.columbia.edu/tag/08IJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS}

section RightDerived

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

variable (f : X ⟶ Y)
  (RF : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
    DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
  (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)

/-- The morphism `(f_* M)[0] ⟶ RF(M[0])`, natural in `M`, for a right derived functor `RF` of the
direct image. -/
def modulePushforwardSingleToRightDerived :
    modulePushforward B S hS f ⋙ DerivedCategory.singleFunctor _ 0 ⟶
      DerivedCategory.singleFunctor _ 0 ⋙ RF :=
  (DCAG.DerivedFunctor.mapSingleQhIso (modulePushforward B S hS f) 0).inv ≫
    Functor.whiskerLeft (HomotopyCategory.singleFunctor _ 0) α ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (DerivedCategory.singleFunctorIsoCompQh _ 0).inv RF

variable [RF.IsRightDerivedFunctor α
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]

include α in
/-- A right derived functor of the direct image maps `D^{≥ n}` to `D^{≥ n}`. -/
theorem isGE_rightDerived_modulePushforward_obj
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (n : ℤ) (hE : E.IsGE n) :
    (RF.obj E).IsGE n :=
  DCAG.SmallDerivedCategory.isGE_obj_of_isGE (modulePushforward B S hS f) RF α
    (fun I hI ↦ isIso_app_of_isKInjective_modulePushforward B S hS f DerivedCategory.Qh RF α I hI)
    E n hE

include α in
/-- A right derived functor of the direct image maps `M[0]` to `D^{≥ 0}`. -/
theorem isGE_rightDerived_modulePushforward_obj_singleFunctor
    (M : Modules.{u, u} B S hS X.1 X.2) :
    (RF.obj ((DerivedCategory.singleFunctor _ 0).obj M)).IsGE 0 :=
  isGE_rightDerived_modulePushforward_obj B S hS f RF α _ 0 inferInstance

include α in
/-- A right derived functor of the direct image along an affine morphism maps `M[0]` to `D^{≤ 0}`
for quasi-coherent `M`. -/
theorem isLE_rightDerived_modulePushforward_obj_singleFunctor_of_isAffineHom
    (hf : IsAffineHom B S hS f.hom) (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) :
    (RF.obj ((DerivedCategory.singleFunctor _ 0).obj M)).IsLE 0 := by
  refine isLE_rightDerived_modulePushforward_of_isAffineHom B S hS f RF α hf _
    (fun q ↦ ?_) 0 inferInstance
  let P := SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
  by_cases hq : q = 0
  · subst hq
    exact P.prop_of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M).symm hM
  · rcases lt_or_gt_of_ne hq with hq | hq
    · exact P.prop_of_isZero (DerivedCategory.isZero_of_isGE _ 0 q hq)
    · exact P.prop_of_isZero (DerivedCategory.isZero_of_isLE _ 0 q hq)

/-- Let `RF` be a right derived functor of the direct image along an affine morphism `f`. For
quasi-coherent `M`, the morphism `(f_* M)[0] ⟶ RF(M[0])` is an isomorphism. -/
theorem isIso_modulePushforwardSingleToRightDerived_app_of_isAffineHom
    (hf : IsAffineHom B S hS f.hom) (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) :
    IsIso ((modulePushforwardSingleToRightDerived B S hS f RF α).app M) := by
  have : PreservesFiniteLimits (modulePushforward B S hS f) :=
    have := (modulePullbackAdjunction B S hS f).rightAdjoint_preservesLimits
    inferInstance
  have := isGE_rightDerived_modulePushforward_obj_singleFunctor B S hS f RF α M
  have := isLE_rightDerived_modulePushforward_obj_singleFunctor_of_isAffineHom B S hS f RF α hf
    M hM
  let _ := Functor.IsRightDerivedFunctor.commShift RF α
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) ℤ
  have : RF.IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated
      (modulePushforward B S hS f) RF α
  rw [DerivedCategory.isIso_iff]
  intro n
  by_cases hn : n = 0
  · subst hn
    have := DCAG.DerivedFunctor.isIso_singleUnitHomology_app (modulePushforward B S hS f) RF α
      (fun M ↦ isGE_rightDerived_modulePushforward_obj_singleFunctor B S hS f RF α M)
      (fun J hJ ↦ DCAG.DerivedFunctor.isIso_unit_app_single_of_injective _ _ _
        (exists_quasiIso_isKInjective_modules B S hS X.1 X.2) J hJ) M
    rw [DCAG.DerivedFunctor.singleUnitHomology_app] at this
    simp only [modulePushforwardSingleToRightDerived, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.map_comp]
    infer_instance
  · rcases lt_or_gt_of_ne hn with hn | hn <;>
      refine isIso_of_source_target_iso_zero _ (?_ : IsZero _).isoZero (?_ : IsZero _).isoZero <;>
      dsimp only [Functor.comp_obj] <;>
      first
        | exact DerivedCategory.isZero_of_isGE _ 0 n hn
        | exact DerivedCategory.isZero_of_isLE _ 0 n hn

end RightDerived

/-- The morphism `(f_* M)[0] ⟶ Rf_* (M[0])`, natural in `M`. -/
abbrev modulePushforwardSingleToDerived (f : X ⟶ Y) :
    modulePushforward B S hS f ⋙ DerivedCategory.singleFunctor _ 0 ⟶
      DerivedCategory.singleFunctor _ 0 ⋙ derivedModulePushforward B S hS f :=
  modulePushforwardSingleToRightDerived B S hS f _ (derivedModulePushforwardUnit B S hS f)

/-- The morphism `(f_* M)[0] ⟶ Rf_* (M[0])` is an isomorphism for affine `f` and quasi-coherent `M`.
-/
theorem isIso_modulePushforwardSingleToDerived_app_of_isAffineHom (f : X ⟶ Y)
    (hf : IsAffineHom B S hS f.hom) (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) :
    IsIso ((modulePushforwardSingleToDerived B S hS f).app M) :=
  isIso_modulePushforwardSingleToRightDerived_app_of_isAffineHom B S hS f _
    (derivedModulePushforwardUnit B S hS f) hf M hM

/-- The isomorphism `Rf_* (M[0]) ≅ (f_* M)[0]` for affine `f` and quasi-coherent `M`. -/
def derivedModulePushforwardSingleIsoOfIsAffineHom (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom)
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite) :
    (derivedModulePushforward B S hS f).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((modulePushforward B S hS f).obj M) :=
  have := isIso_modulePushforwardSingleToDerived_app_of_isAffineHom B S hS f hf M hM
  (asIso ((modulePushforwardSingleToDerived B S hS f).app M)).symm

/-- The isomorphism `Rf_* 𝒪_X ≅ f_* 𝒪_X` for affine `f`. -/
def derivedModulePushforwardStructureModuleIso (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom) :
    (derivedModulePushforward B S hS f).obj
        ((DerivedCategory.singleFunctor _ 0).obj (structureModule X)) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((modulePushforward B S hS f).obj
        (structureModule X)) :=
  derivedModulePushforwardSingleIsoOfIsAffineHom B S hS f hf _
    (SheafOfModules.isQuasicoherentOnSite_unit _)

end AlgebraicGeometry.Space

end
