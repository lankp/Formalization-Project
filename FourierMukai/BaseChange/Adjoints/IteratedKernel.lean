/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.Adjoints.AdjointKernel
import FourierMukai.BaseChange.Adjoints.ProperProjections
import FourierMukai.BaseChange.BoundedCoherent.BaseChangePseudoCoherent
import FourierMukai.BaseChange.BoundedCoherent.NoetherianBaseChange

/-!
# The kernel of the right adjoint and base change to an étale covering

Let `f_i : Y_i ⟶ S'` be proper with `f₁` flat, `t : T ⟶ S'` a morphism of Noetherian algebraic
spaces, and `s : U ⟶ T` such that `s` and `s ≫ t` are quasi-affine.  For a kernel `E` on `Y₁ ×_{S'}
Y₂` the kernels `(E_T)_R` and `(E_R)_T` on the base change to `T` have isomorphic pullbacks to `U`:
both are the kernel of the right adjoint for the base change of `E` to `U`.  The morphism `t` need
not be quasi-affine.

## Main results

* `FourierMukai.BaseChange.nonempty_pullQc_qcHom_iso`: base change of `𝐑𝓗om(E, f^!𝒪)` in a cartesian
  square ([GL26, Lemma 9.2]).
* `FourierMukai.BaseChange.nonempty_pull_rightAdjointKernel_iso`: the comparison over `U`.
* `FourierMukai.BaseChange.isRelPerfOver_rightAdjointKernel_baseChange`: if `E_R` is relatively
  perfect over each `Y_i`, then `(E_T)_R` is relatively perfect over each `Y_i ×_{S'} T`.

## References

* [GL26, Lemma 9.2, Corollary 6.18, Theorem 6.16].

## Tags

integral transform, right adjoint, base change, relatively perfect
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect
open FourierMukai.Duality (IsQcqsHom upperTimes)
open FourierMukai.IntegralTransform (structureQcObj)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

/-- **Base change of the relative dual** in a cartesian square `g' ≫ f = f' ≫ g` of Noetherian
algebraic spaces with `f` proper and flat and `g` quasi-affine: `L(g')^*𝐑𝓗om(E, f^!𝒪)` is isomorphic
to `𝐑𝓗om(L(g')^*E, f'^!𝒪)` for `E ∈ D^b_coh` `f`-perfect ([GL26, Lemma 9.2]). -/
theorem nonempty_pullQc_qcHom_iso {X Y X' Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {g : X' ⟶ X}
    {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (sq : IsPullback g' f' f g) (hX : IsNoetherianSpace hZ X)
    (hX' : IsNoetherianSpace hZ X') (hfp : IsProperHom f) (hfl : IsFlatHom f)
    (hfp' : IsProperHom f') (hg : AlgebraicSpace.IsQuasiAffineHom g)
    (hf : IsQcqsHom hZ f) (hf' : IsQcqsHom hZ f')
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    {Q' : D B S hS Y' ⥤ (Dqc Y').FullSubcategory} (adjY' : (Dqc Y').ι ⊣ Q')
    (E : (Dqc Y).FullSubcategory)
    (hE : DbCoh Y E.obj) (hE' : RelativelyPerfect.IsRelativelyPerfect f E.obj) :
    Nonempty ((pullQc g').obj ((qcHom adjY E).obj ((upperTimes f hf).obj (structureQcObj X))) ≅
      (qcHom adjY' ((pullQc g').obj E)).obj ((upperTimes f' hf').obj (structureQcObj X'))) := by
  have hY := isNoetherianSpace_of_isProperHom hZ f hX hfp
  have hY' := isNoetherianSpace_of_isProperHom hZ f' hX' hfp'
  let F : spOfNoetherian hY ⟶ spOfNoetherian hX := ObjectProperty.homMk f
  let G : spOfNoetherian hX' ⟶ spOfNoetherian hX := ObjectProperty.homMk g
  let F' : spOfNoetherian hY' ⟶ spOfNoetherian hX' := ObjectProperty.homMk f'
  let G' : spOfNoetherian hY' ⟶ spOfNoetherian hY := ObjectProperty.homMk g'
  have sq' : IsPullback G'.hom F'.hom F.hom G.hom := sq
  have h := isIso_relativeDualBaseChange_of_isFlat sq' adjY adjY' hX hY hfp hfl hg E hE hE'
  exact ⟨@asIso _ _ _ _ _ h⟩

/-- The functor `𝐑𝓗om(E, -)` on `D_qc(X)` depends on `E` up to isomorphism only. -/
def qcHomObjIso {X : AlgebraicSpaces B S hS} {Q : D B S hS X ⥤ (Dqc X).FullSubcategory}
    (adj : (Dqc X).ι ⊣ Q) {E E' : (Dqc X).FullSubcategory} (e : E ≅ E')
    (A : (Dqc X).FullSubcategory) : (qcHom adj E).obj A ≅ (qcHom adj E').obj A :=
  Q.mapIso (((AlgebraicSpace.sheafHom X).mapIso ((Dqc X).ι.mapIso e.symm).op).app A.obj)

section Iterated

variable {S' T U Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')
  (s : U ⟶ T) (hS' : IsNoetherianSpace hZ S') (hT : IsNoetherianSpace hZ T)
  (hU : IsNoetherianSpace hZ U) (hs : AlgebraicSpace.IsQuasiAffineHom s)
  (hst : AlgebraicSpace.IsQuasiAffineHom (s ≫ t))
  (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂)
  (E : (Dqc (pullback f₁ f₂)).FullSubcategory) (hE : DbCoh _ E.obj)
  (hE₂ : IsRelPerfOverSnd f₁ f₂ E.obj)
  {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
  {QT : D B S hS (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)) ⥤
    (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).FullSubcategory}
  (adjZT : (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).ι ⊣ QT)

include hU hs hst hfl₁ hE hE₂ in
/-- **Comparison of `(E_T)_R` and `(E_R)_T` over a covering.**  Let `f_i : Y_i ⟶ S'` be proper with
`f₁` flat, `t : T ⟶ S'` a morphism of Noetherian algebraic spaces, `s : U ⟶ T` with `s` and `s ≫ t`
quasi-affine and `U` Noetherian, and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` relatively perfect over `Y₂`.  Then
the pullbacks of `(E_T)_R` and of `(E_R)_T` to the base change to `U` are isomorphic: both are the
kernel of the right adjoint for the base change of `E` to `U` ([GL26, Lemma 9.2]). -/
theorem nonempty_pull_rightAdjointKernel_iso :
    Nonempty (IntegralTransform.baseChangeKernel (pullback.snd f₁ t) (pullback.snd f₂ t) s
        (properRightAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hT (isProperHom_snd hf₁)
          (isProperHom_snd hf₂) adjZT ((pullQc (cubeMap f₁ f₂ t)).obj E)).obj ≅
      IntegralTransform.baseChangeKernel (pullback.snd f₁ t) (pullback.snd f₂ t) s
        (IntegralTransform.baseChangeKernel f₁ f₂ t (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ
          E).obj)) := by
  let g₁ := pullback.snd f₁ t
  let g₂ := pullback.snd f₂ t
  have hg₁ : IsProperHom g₁ := isProperHom_snd hf₁
  have hg₂ : IsProperHom g₂ := isProperHom_snd hf₂
  have hY₂ := isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hY₂U := isNoetherianSpace_of_isProperHom hZ (pullback.snd g₂ s) hU (isProperHom_snd hg₂)
  have hWU := isNoetherianSpace_of_isProperHom hZ (pullback.snd (pullback.snd g₁ s)
    (pullback.snd g₂ s)) hY₂U (isProperHom_snd (isProperHom_snd hg₁))
  have hpU := isQcqsHom_snd_of_isProperHom (pullback.snd g₁ s) (pullback.snd g₂ s) hU
    (isProperHom_snd hg₁) (isProperHom_snd hg₂)
  let adjU := coheratorAdj hZ _ hWU.1 hWU.2.1
  -- `((E_T)_R)_U` is the relative dual of `(E_T)_U`
  obtain ⟨⟨e₁⟩, -⟩ := FourierMukai.BaseChange.rightAdjointKernel_baseChange hZ
    g₁ g₂ s hT hU hs hg₁ (isFlatHom_snd f₁ t hfl₁) hg₂
    ((pullQc (cubeMap f₁ f₂ t)).obj E)
    (isPseudoCoherent_smallEtaleDerivedModulePullback _ _ hE.2)
    (isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace hZ f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hE₂)
    (isQcqsHom_snd_of_isProperHom g₁ g₂ hT hg₁ hg₂) adjZT hpU adjU
  -- `(E_R)_U` is the relative dual of `E_U`, over `Y₂ ×_{S'} U ⟶ Y₂`
  have sq := (isPullback_cubeMap_snd g₁ g₂ s).paste_horiz (isPullback_cubeMap_snd f₁ f₂ t)
  have hq : AlgebraicSpace.IsQuasiAffineHom (pullback.fst g₂ s ≫ pullback.fst f₂ t) :=
    AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback (AlgebraicSpaces.isPullback_hom B S hS
      ((IsPullback.of_hasPullback g₂ s).paste_horiz (IsPullback.of_hasPullback f₂ t)).flip) hst
  obtain ⟨e₂⟩ := nonempty_pullQc_qcHom_iso sq hY₂ hY₂U (isProperHom_snd hf₁)
    (isFlatHom_snd f₁ f₂ hfl₁)
    (isProperHom_snd (isProperHom_snd hg₁)) hq
    (isQcqsHom_snd_of_isProperHom f₁ f₂ hS' hf₁ hf₂) hpU adjZ adjU E hE hE₂
  let κ (A : (Dqc (pullback f₁ f₂)).FullSubcategory) :
      (pullQc (cubeMap g₁ g₂ s ≫ cubeMap f₁ f₂ t)).obj A ≅
        (pullQc (cubeMap g₁ g₂ s)).obj ((pullQc (cubeMap f₁ f₂ t)).obj A) :=
    ObjectProperty.isoMk _ ((FourierMukai.BaseChange.pullComp B S hS (cubeMap g₁ g₂ s)
      (cubeMap f₁ f₂ t)).app A.obj)
  exact ⟨(Dqc _).ι.mapIso (e₁ ≪≫ (e₂ ≪≫ qcHomObjIso adjU (κ E) _).symm ≪≫ κ _)⟩

end Iterated

section Descent

variable {S' T Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')
  (hS' : IsNoetherianSpace hZ S') (hT : IsNoetherianSpace hZ T) (hf₁ : IsProperHom f₁)
  (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
  (E : (Dqc (pullback f₁ f₂)).FullSubcategory) (hE : DbCoh _ E.obj)
  (hE₂ : IsRelPerfOverSnd f₁ f₂ E.obj)
  {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
  (hR₁ : IsRelPerfOverFst f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)
  (hR₂ : IsRelPerfOverSnd f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)
  {QT : D B S hS (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)) ⥤
    (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).FullSubcategory}
  (adjZT : (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).ι ⊣ QT)

include hfl₁ hfl₂ hE hE₂ hR₁ hR₂ in
/-- Let `f_i : Y_i ⟶ S'` be proper and flat, `t : T ⟶ S'` a morphism of Noetherian algebraic spaces,
and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` relatively perfect over `Y₂`, with kernel `E_R` of the right adjoint
relatively perfect over each `Y_i`.  Then the kernel `(E_T)_R` of the right adjoint for the base
change `E_T` is relatively perfect over each `Y_i ×_{S'} T`. -/
theorem isRelPerfOver_rightAdjointKernel_baseChange :
    IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
        (properRightAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hT (isProperHom_snd hf₁)
          (isProperHom_snd hf₂) adjZT ((pullQc (cubeMap f₁ f₂ t)).obj E)).obj ∧
      IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
        (properRightAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hT (isProperHom_snd hf₁)
          (isProperHom_snd hf₂) adjZT ((pullQc (cubeMap f₁ f₂ t)).obj E)).obj := by
  -- an étale presentation `s : U ⟶ T` by an affine scheme; `s` and `s ≫ t` are quasi-affine
  obtain ⟨U, s, hU, hs, hs'⟩ := RelativelyPerfect.exists_affine_etale_chart T hT.1
  have hUN := isNoetherianSpace_yonedaSpace_of_isEtale hZ hT U hU s hs
  have hUq : Scheme.IsQuasiAffine ((BigFppfOver.toScheme B S hS).obj U) := by
    have := hU
    infer_instance
  obtain ⟨e⟩ := nonempty_pull_rightAdjointKernel_iso f₁ f₂ t s hS' hT hUN
    (AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine hZ hT.2.1 U hUq s)
    (AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine hZ hS'.2.1 U hUq (s ≫ t)) hf₁ hfl₁ hf₂ E hE
      hE₂
    adjZ adjZT
  have hg₁ := isProperHom_snd (f₂ := t) hf₁
  have hg₂ := isProperHom_snd (f₂ := t) hf₂
  have hgl₁ := isFlatHom_snd f₁ t hfl₁
  have hgl₂ := isFlatHom_snd f₂ t hfl₂
  refine ⟨(isRelPerfOverFst_iff_exists_faithfullyFlat_baseChangeKernel hZ _ _ hT hg₁ hg₂ hgl₂
      (ObjectProperty.FullSubcategory.property _)).2
      ⟨_, s, hUN, isFlat_of_isEtale B S hS hs, hs',
        RelativelyPerfect.isRelativelyPerfect_of_iso e.symm ?_⟩,
    (isRelPerfOverSnd_iff_exists_faithfullyFlat_baseChangeKernel hZ _ _ hT hg₁ hgl₁ hg₂
      (ObjectProperty.FullSubcategory.property _)).2
      ⟨_, s, hUN, isFlat_of_isEtale B S hS hs, hs',
        RelativelyPerfect.isRelativelyPerfect_of_iso e.symm ?_⟩⟩
  · exact isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace hZ _ _ s hT hUN hg₁ hg₂ hgl₂
      (isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace hZ f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ hR₁)
  · exact isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace hZ _ _ s hT hUN hg₁ hgl₁ hg₂
      (isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace hZ f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hR₂)

end Descent

end FourierMukai.BaseChange
