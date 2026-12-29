/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.BetaCube
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.BetaBaseChangeMap
public import TopicsForDerivedCategoriesInGeometry.Duality.BaseChange
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.FlatDirectImage

/-!
# The base change map of `(-)^×` at a flat direct image

Let `W = X ×_Z Y` be a cartesian square of quasi-compact quasi-separated algebraic spaces with
`v : Y ⟶ Z` flat, and let `θ : Z₁ ⟶ Z` be flat.  This file compares the base change map
`Lu^*g^× ⟶ f^×Lv^*` at `Rθ_* M` with the base change map of the square pulled back to `Z₁`.

## Main results

* `pushQcPullQcIsoOfIsFlat`: base change for the direct image under a flat morphism;
* `isIso_map_upperTimesBaseChange_app_pushQc_iff_of_isQcqsHom`: a functor inverts the base change
map at `Rθ_* M` if and only if it inverts the direct image under `θW` of the base change map at `M`
of the square pulled back to `Z₁`.

## Implementation notes

The base change map is the mate of the inverse of the `^*`-`_*` base change map
(`upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap`), so that the comparison is
`PullPushData.isIso_map_beta_app_push_iff` for `D_qc` of quasi-compact quasi-separated algebraic
spaces.

## References

* [GL26, §7.2]
* [Stacks, Tag 08IR], [Stacks, Tag 0E5D]

## Tags

Grothendieck duality, base change, direct image, flat morphism, algebraic space
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.Duality

open DCAG.AlgebraicSpace

open DCAG.BaseChange DCAG.Mates

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Base change of a flat direct image**: for a cartesian square `W = X ×_Z Y` with `g : X ⟶ Z`
flat, `Lv^* ∘ Rg_* ≅ Rf_* ∘ Lu^*` ([Stacks, Tag 08IR]; `X` and `Y` are Tor independent over `Z`). -/
def pushQcPullQcIsoOfIsFlat {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z}
    {v : Y ⟶ Z} (sq : IsPullback u f g v) (hg : IsQcqsHom g) (hf : IsQcqsHom f)
    (hgf : Space.IsFlat B S hS g.hom) :
    pushQc g hg.qc hg.qs ⋙ pullQc v ≅ pullQc u ⋙ pushQc f hf.qc hf.qs :=
  @asIso _ _ _ _ (quasicoherentDerivedBaseChange g v f u sq.w hg.qc hg.qs hf.qc hf.qs)
    (isIso_quasicoherentDerivedBaseChange _ _ _ _ _ _ _ _ _ fun K ↦
      isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS g v f u sq hg.qc hg.qs
        (torIndependent_of_isFlat_left g v hgf) K.obj K.property)

variable {W X Y Z W₁ X₁ Y₁ Z₁ : Sp B S hS}
  {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}
  {u₁ : W₁ ⟶ X₁} {f₁ : W₁ ⟶ Y₁} {g₁ : X₁ ⟶ Z₁} {v₁ : Y₁ ⟶ Z₁}
  {θW : W₁ ⟶ W} {θX : X₁ ⟶ X} {θY : Y₁ ⟶ Y} {θ : Z₁ ⟶ Z}

/-- **The base change map of `(-)^×` at a flat direct image**, for the category `Sp` of
quasi-compact quasi-separated algebraic spaces; see
`isIso_map_upperTimesBaseChange_app_pushQc_iff_of_isQcqsHom` for the statement. -/
theorem isIso_map_upperTimesBaseChange_app_pushQc_iff {C : Type*} [Category* C]
    (F : (AlgebraicSpace.Dqc W.obj).FullSubcategory ⥤ C)
    (sq : IsPullback u.hom f.hom g.hom v.hom) (sq₁ : IsPullback u₁.hom f₁.hom g₁.hom v₁.hom)
    (sqg : IsPullback θX.hom g₁.hom g.hom θ.hom) (sqf : IsPullback θW.hom f₁.hom f.hom θY.hom)
    (sqv : IsPullback v₁.hom θY.hom θ.hom v.hom) (squ : IsPullback u₁.hom θW.hom θX.hom u.hom)
    (hv : Space.IsFlat B S hS v.hom.hom) (hv₁ : Space.IsFlat B S hS v₁.hom.hom)
    (hu : Space.IsFlat B S hS u.hom.hom) (hθ : Space.IsFlat B S hS θ.hom.hom)
    (hθY : Space.IsFlat B S hS θY.hom.hom) (M : (AlgebraicSpace.Dqc Z₁.obj).FullSubcategory) :
    IsIso (F.map ((upperTimesBaseChange sq (isQcqsHom g) Y.property.1 Y.property.2 hv).app
      ((pushQc θ.hom (isQcqsHom θ).qc (isQcqsHom θ).qs).obj M))) ↔
    IsIso (F.map ((pushQc θW.hom (isQcqsHom θW).qc (isQcqsHom θW).qs).map
      ((upperTimesBaseChange sq₁ (isQcqsHom g₁) Y₁.property.1 Y₁.property.2 hv₁).app M))) := by
  have h := isIso_theta_of_isFlat sq hv
  have h₁ := isIso_theta_of_isFlat sq₁ hv₁
  have := isIso_theta_of_isFlat sqg hθ
  have := isIso_theta_of_isFlat sqf hθY
  have := isIso_theta_of_isFlat sqv hv
  have := isIso_theta_of_isFlat squ hu
  have e : upperTimesBaseChange sq (isQcqsHom g) Y.property.1 Y.property.2 hv =
      upperTimesBeta sq h :=
    (upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap sq h
      (torIndependent_of_isFlat g.hom hv)).symm
  have e₁ : upperTimesBaseChange sq₁ (isQcqsHom g₁) Y₁.property.1 Y₁.property.2 hv₁ =
      upperTimesBeta sq₁ h₁ :=
    (upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap sq₁ h₁
      (torIndependent_of_isFlat g₁.hom hv₁)).symm
  rw [e, e₁]
  exact dqcPullPushData.isIso_map_beta_app_push_iff (commSq_of_isPullback sq)
    (commSq_of_isPullback sq₁) (commSq_of_isPullback sqg) (commSq_of_isPullback sqf)
    (commSq_of_isPullback sqv) (commSq_of_isPullback squ) F (Mates.upperTimesAdj g)
    (Mates.upperTimesAdj f) (Mates.upperTimesAdj g₁) (Mates.upperTimesAdj f₁) M

/-- **The base change map of `(-)^×` at a flat direct image**: let `W = X ×_Z Y` be a cartesian
square with `v : Y ⟶ Z` flat, let `θ : Z₁ ⟶ Z` be flat, and let `W₁ = X₁ ×_{Z₁} Y₁` be the square
pulled back to `Z₁`, all spaces being quasi-compact and quasi-separated.  A functor on `D_qc(W)`
inverts the base change map `Lu^*g^×Rθ_*M ⟶ f^×Lv^*Rθ_*M` if and only if it inverts `RθW_*` of the
base change map `Lu₁^*g₁^×M ⟶ f₁^×Lv₁^*M`. -/
theorem isIso_map_upperTimesBaseChange_app_pushQc_iff_of_isQcqsHom
    {W X Y Z W₁ X₁ Y₁ Z₁ : AlgebraicSpaces B S hS} {C : Type*} [Category* C]
    (F : (AlgebraicSpace.Dqc W).FullSubcategory ⥤ C)
    {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z} {u₁ : W₁ ⟶ X₁} {f₁ : W₁ ⟶ Y₁} {g₁ : X₁ ⟶ Z₁}
    {v₁ : Y₁ ⟶ Z₁} {θW : W₁ ⟶ W} {θX : X₁ ⟶ X} {θY : Y₁ ⟶ Y} {θ : Z₁ ⟶ Z}
    (sq : IsPullback u f g v) (sq₁ : IsPullback u₁ f₁ g₁ v₁) (sqg : IsPullback θX g₁ g θ)
    (sqf : IsPullback θW f₁ f θY) (sqv : IsPullback v₁ θY θ v) (squ : IsPullback u₁ θW θX u)
    (hW : IsQcqs W) (hY : IsQcqs Y) (hZ' : IsQcqs Z) (hY₁ : IsQcqs Y₁)
    (hg : IsQcqsHom g) (hg₁ : IsQcqsHom g₁) (hθq : IsQcqsHom θ) (hθW : IsQcqsHom θW)
    (hv : Space.IsFlat B S hS v.hom) (hv₁ : Space.IsFlat B S hS v₁.hom)
    (hu : Space.IsFlat B S hS u.hom) (hθ : Space.IsFlat B S hS θ.hom)
    (hθY : Space.IsFlat B S hS θY.hom) (M : (AlgebraicSpace.Dqc Z₁).FullSubcategory) :
    IsIso (F.map ((upperTimesBaseChange sq hg hY.1 hY.2 hv).app
      ((pushQc θ hθq.qc hθq.qs).obj M))) ↔
    IsIso (F.map ((pushQc θW hθW.qc hθW.qs).map
      ((upperTimesBaseChange sq₁ hg₁ hY₁.1 hY₁.2 hv₁).app M))) := by
  have hsp (V : AlgebraicSpaces B S hS) (hV : IsQcqs V) : ∃ V' : Sp B S hS, V'.obj = V :=
    ⟨⟨V, hV⟩, rfl⟩
  have hhom {V V' : Sp B S hS} (k : V.obj ⟶ V'.obj) : ∃ k' : V ⟶ V', k'.hom = k := ⟨⟨k⟩, rfl⟩
  obtain ⟨W, rfl⟩ := hsp W hW
  obtain ⟨X, rfl⟩ := hsp X ⟨hg.srcQc, hg.srcQs⟩
  obtain ⟨Y, rfl⟩ := hsp Y hY
  obtain ⟨Z, rfl⟩ := hsp Z hZ'
  obtain ⟨W₁, rfl⟩ := hsp W₁ ⟨hθW.srcQc, hθW.srcQs⟩
  obtain ⟨X₁, rfl⟩ := hsp X₁ ⟨hg₁.srcQc, hg₁.srcQs⟩
  obtain ⟨Y₁, rfl⟩ := hsp Y₁ hY₁
  obtain ⟨Z₁, rfl⟩ := hsp Z₁ ⟨hθq.srcQc, hθq.srcQs⟩
  obtain ⟨u, rfl⟩ := hhom u
  obtain ⟨f, rfl⟩ := hhom f
  obtain ⟨g, rfl⟩ := hhom g
  obtain ⟨v, rfl⟩ := hhom v
  obtain ⟨u₁, rfl⟩ := hhom u₁
  obtain ⟨f₁, rfl⟩ := hhom f₁
  obtain ⟨g₁, rfl⟩ := hhom g₁
  obtain ⟨v₁, rfl⟩ := hhom v₁
  obtain ⟨θW, rfl⟩ := hhom θW
  obtain ⟨θX, rfl⟩ := hhom θX
  obtain ⟨θY, rfl⟩ := hhom θY
  obtain ⟨θ, rfl⟩ := hhom θ
  exact isIso_map_upperTimesBaseChange_app_pushQc_iff F sq sq₁ sqg sqf sqv squ hv hv₁ hu hθ hθY M

end DCAG.Duality
