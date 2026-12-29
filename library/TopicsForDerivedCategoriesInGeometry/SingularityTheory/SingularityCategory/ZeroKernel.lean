/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Functor.IsZero
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.BaseChange
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Regular

/-!
# The integral transform with zero kernel on singularity categories

Let `f_i : Y_i ⟶ S'` be proper morphisms to a Noetherian algebraic space.  The functor
`Φ_0^sg : D_sg(Y₁) ⥤ D_sg(Y₂)` of the zero kernel is zero, so it is an equivalence if and only if
both singularity categories are trivial, that is, `Y₁` and `Y₂` are regular.  The same holds after a
quasi-affine base change `T ⟶ S'`, with the fibre products `Y_i ×_{S'} T`.

## Main results

* `DCAG.SingularityCategory.isEquivalence_transformSg_iff_of_isZero`: the first statement.
* `DCAG.SingularityCategory.isEquivalence_fibreTransformSg_iff_of_isZero`: the second.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Section 1.

## Tags

singularity category, integral transform, zero kernel, regular algebraic space
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open DCAG.AlgebraicSpace DCAG.BaseChange DCAG.IntegralTransform
  DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- If an exact functor `F` sends the objects of `D^b_coh(Y₁)` to zero, then so does the functor
induced on singularity categories. -/
theorem isZero_dsgMap_obj {Y₁ Y₂ : AlgebraicSpaces B S hS} (F : D B S hS Y₁ ⥤ D B S hS Y₂)
    [F.CommShift ℤ] [F.IsTriangulated] (hb : DbCoh Y₁ ≤ (DbCoh Y₂).inverseImage F)
    (hp : Perf Y₁ ≤ (Perf Y₂).inverseImage F) (hF : ∀ A, DbCoh Y₁ A → IsZero (F.obj A))
    (A : Dsg Y₁) : IsZero ((dsgMap F hb hp).obj A) := by
  have := Localization.essSurj (toDsg Y₁) (perfDbCoh Y₁).trW
  let A' := (toDsg Y₁).objPreimage A
  have h : IsZero ((dbCohMap F hb).obj A') :=
    IsZero.of_full_of_faithful_of_isZero (DbCoh Y₂).ι _ (hF A'.obj A'.property)
  exact ((toDsg Y₂).map_isZero h).of_iso
    ((dsgMap F hb hp).mapIso ((toDsg Y₁).objObjPreimageIso A).symm ≪≫
      (toDsgCompDsgMapIso F hb hp).app A')

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
  (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
  {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K) (h₁ : IsRelPerfOverFst f₁ f₂ K)
  (h₂ : IsRelPerfOverSnd f₁ f₂ K)

/-- **The transform with zero kernel.**  Let `f_i : Y_i ⟶ S'` be proper with `S'` Noetherian.  For a
zero object `K`, the functor `Φ_K^sg : D_sg(Y₁) ⥤ D_sg(Y₂)` is an equivalence if and only if `Y₁`
and `Y₂` are regular. -/
theorem isEquivalence_transformSg_iff_of_isZero (h : IsZero K) :
    (transformSg f₁ f₂ hS' hf₁ hf₂ hK h₁ h₂).IsEquivalence ↔
      IsRegularSpace Y₁ ∧ IsRegularSpace Y₂ := by
  have hY₁ := isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  rw [isRegularSpace_iff_forall_isZero_dsg hY₁, isRegularSpace_iff_forall_isZero_dsg hY₂,
    transformSg_eq]
  exact Functor.isEquivalence_iff_of_forall_isZero_obj _
    (isZero_dsgMap_obj _ _ _ fun A _ ↦ isZero_spanTransform_obj _ _ h A)

/-- **The transform with zero kernel after base change.**  In the situation of
`isEquivalence_transformSg_iff_of_isZero` let the `f_i` be flat and `t : T ⟶ S'` a quasi-affine
morphism of Noetherian algebraic spaces.  Then `Φ_{K_T}^sg` is an equivalence if and only if
`Y₁ ×_{S'} T` and `Y₂ ×_{S'} T` are regular. -/
theorem isEquivalence_fibreTransformSg_iff_of_isZero {T : AlgebraicSpaces B S hS} (t : T ⟶ S')
    (hT : IsNoetherianSpace T) (ht : AlgebraicSpace.IsQuasiAffineHom t) (hfl₁ : IsFlatHom f₁)
    (hfl₂ : IsFlatHom f₂) (h : IsZero K) :
    (fibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).IsEquivalence ↔
      IsRegularSpace (pullback f₁ t) ∧ IsRegularSpace (pullback f₂ t) := by
  rw [fibreTransformSg_eq]
  exact isEquivalence_transformSg_iff_of_isZero _ _ _ _ _ _ _ _
    ((pull (cubeMap f₁ f₂ t)).map_isZero h)

end DCAG.SingularityCategory
