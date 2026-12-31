/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDerivedModulePushforwardSingle
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PullPush
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedAffinePushforwardPerfect
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic

/-!
# Perfect direct images of structure sheaves and perfect modules

Let `φ : K ⟶ T` be a morphism of affine schemes, with rings of functions `R'` and `R`.  If the
derived direct image of `𝒪_K` on `T` is perfect, then `R'` is a perfect `R`-module.

## Main results

* `DCAG.Perfectness.isPerfect_single_restrictScalars_of_perf_push`: the statement
  above.

## References

* [GL26b], proof of Lemma 5.6
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Perfectness

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {K T : BigFppfOver B S hS}
  [IsAffine ((BigFppfOver.toScheme B S hS).obj K)] [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]

/-- For a morphism `φ : K ⟶ T` of affine schemes with rings of functions `R'` and `R`, the derived
sections of `Rφ_*𝒪_K` are the `R`-module `R'` in degree `0`. -/
theorem nonempty_derivedSections_push_structureObj_iso (φ : K ⟶ T) :
    Nonempty ((representedAffineDerivedSections B S hS T).obj
        ((push (representedSpaceMap B S hS φ)).obj (IntegralTransform.structureObj _)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} _) 0).obj
        ((ModuleCat.restrictScalars.{u, u, u} (representedAffineRingHom B S hS φ)).obj
          (ModuleCat.of _ Γ((BigFppfOver.toScheme B S hS).obj K, ⊤)))) := by
  let R' := ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj K, ⊤)
    Γ((BigFppfOver.toScheme B S hS).obj K, ⊤)
  let M := (ModuleCat.restrictScalars.{u, u, u} (representedAffineRingHom B S hS φ)).obj R'
  let g := representedSpaceMap B S hS φ
  have hg : IsAffineHom B S hS g.hom :=
    isAffineHom_of_presheaf
      ((AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
        @_root_.AlgebraicGeometry.IsAffineHom.{u} φ).2
        (isAffineHom_of_isAffine ((BigFppfOver.toScheme B S hS).map φ)))
  let N := (representedAffineAssociated B S hS K).obj R'
  have hN : N.IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_representedAffineAssociated_obj B S hS K R'
  let singleK := DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS (yoneda.obj K)
    (isAlgebraicSpace_yoneda B S hS K)) 0
  let singleT := DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS (yoneda.obj T)
    (isAlgebraicSpace_yoneda B S hS T)) 0
  let e₁ : IntegralTransform.structureObj ⟨yoneda.obj K, isAlgebraicSpace_yoneda B S hS K⟩ ≅
    singleK.obj N :=
    singleK.mapIso (representedAffineAssociatedObjUnitIso B S hS K).symm
  let e₂ : (push g).obj (singleK.obj N) ≅ singleT.obj ((modulePushforward B S hS g).obj N) :=
    derivedModulePushforwardSingleIsoOfIsAffineHom B S hS g hg N hN
  let e₃ := singleT.mapIso ((representedAffineAssociatedModulePushforwardIso B S hS φ).app R')
  let e₄ := ((representedAffineAssociated B S hS T).mapDerivedCategorySingleFunctor 0).app M
  let e₅ := asIso ((representedAffineDerivedAdjunction B S hS T).unit.app
    ((DerivedCategory.singleFunctor _ 0).obj M))
  exact ⟨(representedAffineDerivedSections B S hS T).mapIso
    ((push g).mapIso e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄.symm) ≪≫ e₅.symm⟩

/-- If the derived direct image of `𝒪_K` along a morphism `φ : K ⟶ T` of affine schemes is perfect,
then the ring of functions of `K` is a perfect module over that of `T`. -/
theorem isPerfect_single_restrictScalars_of_perf_push (φ : K ⟶ T)
    (h : Perf _ ((push (representedSpaceMap B S hS φ)).obj (IntegralTransform.structureObj _))) :
    DCAG.Perfect.IsPerfect ((DerivedCategory.singleFunctor (ModuleCat.{u} _) 0).obj
        ((ModuleCat.restrictScalars.{u, u, u} (representedAffineRingHom B S hS φ)).obj
          (ModuleCat.of _ Γ((BigFppfOver.toScheme B S hS).obj K, ⊤)))) := by
  obtain ⟨e⟩ := nonempty_derivedSections_push_structureObj_iso φ
  obtain ⟨P, a, b, ha, hb, hfin, hproj, ⟨e'⟩⟩ :=
    isPerfect_representedAffineDerivedSections_obj B S hS T _ h
  exact ⟨P, a, b, ha, hb, hfin, hproj, ⟨e.symm ≪≫ e'⟩⟩

end DCAG.Perfectness
