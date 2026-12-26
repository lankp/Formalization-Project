/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.Adjoints.AdjointKernel

/-!
# Integral transforms over a fibre product of proper morphisms

For proper morphisms `f_i : Y_i ⟶ S'` with `S'` Noetherian, the projections of `Y₁ ×_{S'} Y₂` are
quasi-compact and quasi-separated morphisms of quasi-compact quasi-separated algebraic spaces.  So a
kernel `E ∈ D_qc(Y₁ ×_{S'} Y₂)` defines integral transforms in both directions on `D_qc`, and the
kernel `E_R` of the right adjoint of `Φ_E`.

## Main definitions

* `FourierMukai.BaseChange.qcTransform`, `…qcSymmTransform`: the integral transforms on `D_qc` with
  kernel `E`, from `Y₁` to `Y₂` and from `Y₂` to `Y₁`.
* `FourierMukai.BaseChange.properRightAdjointKernel`: the kernel `E_R`.
* `FourierMukai.BaseChange.rightAdjointObjIso`: `E_R` is computed by any right adjoints of `Rp₂_*`
  and of `- ⊗^L E` on `D_qc`.

## Main results

* `FourierMukai.BaseChange.isFlatHom_snd`, `…isQcqsHom_fst_of_isProperHom`,
  `…isQcqsHom_snd_of_isProperHom`: properties of the projections.

## Tags

fibre product, proper morphism, integral transform, right adjoint
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})} {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
  (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)

omit hZ in
/-- The second projection of `Y₁ ×_{S'} Y₂` is flat for `f₁ : Y₁ ⟶ S'` flat. -/
theorem isFlatHom_snd (hf₁ : IsFlatHom f₁) : IsFlatHom (pullback.snd f₁ f₂) :=
  (isFlat_isStableUnderBaseChange B S hS).of_isPullback (IsPullback.of_hasPullback f₁ f₂) hf₁

include hS' hf₁ hf₂

/-- For `f₁`, `f₂` proper and `S'` Noetherian, the first projection of `Y₁ ×_{S'} Y₂` is a
quasi-compact quasi-separated morphism of quasi-compact quasi-separated algebraic spaces. -/
theorem isQcqsHom_fst_of_isProperHom :
    FourierMukai.Duality.IsQcqsHom hZ (pullback.fst f₁ f₂) :=
  have hY₁ := isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  isQcqsHom_fst hZ f₁ f₂ hY₁
    (isNoetherianSpace_of_isProperHom hZ _ hY₁ (isProperHom_fst (f₁ := f₁) hf₂)) hf₂

/-- For `f₁`, `f₂` proper and `S'` Noetherian, the second projection of `Y₁ ×_{S'} Y₂` is a
quasi-compact quasi-separated morphism of quasi-compact quasi-separated algebraic spaces. -/
theorem isQcqsHom_snd_of_isProperHom :
    FourierMukai.Duality.IsQcqsHom hZ (pullback.snd f₁ f₂) :=
  have hY₂ := isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  isQcqsHom_snd hZ f₁ f₂ hY₂
    (isNoetherianSpace_of_isProperHom hZ _ hY₂ (isProperHom_snd (f₂ := f₂) hf₁)) hf₁

omit hS' hf₁ hf₂

/-- The integral transform `Φ_E = Rp₂_*(Lp₁^*(-) ⊗^L E) : D_qc(Y₁) ⥤ D_qc(Y₂)`, for `f₁`, `f₂`
proper and `S'` Noetherian. It is an abbreviation, so that the lemmas on `transform` apply. -/
abbrev qcTransform (E : (Dqc (pullback f₁ f₂)).FullSubcategory) :
    (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory :=
  transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
    (isQcqsHom_snd_of_isProperHom f₁ f₂ hS' hf₁ hf₂).qc
    (isQcqsHom_snd_of_isProperHom f₁ f₂ hS' hf₁ hf₂).qs E

/-- The integral transform `Rp₁_*(Lp₂^*(-) ⊗^L E) : D_qc(Y₂) ⥤ D_qc(Y₁)` in the other direction, for
`f₁`, `f₂` proper and `S'` Noetherian.  It is an abbreviation, so that the lemmas on `transform`
apply. -/
abbrev qcSymmTransform (E : (Dqc (pullback f₁ f₂)).FullSubcategory) :
    (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory :=
  transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
    (isQcqsHom_fst_of_isProperHom f₁ f₂ hS' hf₁ hf₂).qc
    (isQcqsHom_fst_of_isProperHom f₁ f₂ hS' hf₁ hf₂).qs E

/-- The kernel `E_R = 𝐑𝓗om(E, p₂^!𝒪_{Y₂})` of the right adjoint of `Φ_E`, for `f₁`, `f₂` proper and
`S'` Noetherian; `adjZ` is a choice of the coherator.  It is an abbreviation, so that the lemmas on
`rightAdjointKernel` apply. -/
abbrev properRightAdjointKernel
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) (E : (Dqc (pullback f₁ f₂)).FullSubcategory) :
    (Dqc (pullback f₁ f₂)).FullSubcategory :=
  rightAdjointKernel f₁ f₂ (isQcqsHom_snd_of_isProperHom f₁ f₂ hS' hf₁ hf₂) adjZ E

/-- The kernel `E_R` does not depend on the choice of the right adjoints: if `P` is right adjoint to
`Rp₂_*` and `H` is right adjoint to `- ⊗^L E`, both on `D_qc(Y₁ ×_{S'} Y₂)`, then
`H(P(𝒪_{Y₂})) ≅ E_R`. -/
def rightAdjointObjIso {P : D B S hS Y₂ ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjP : (Dqc (pullback f₁ f₂)).ι ⋙ push (pullback.snd f₁ f₂) ⊣ P)
    {H Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) (E : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (adjH : (Dqc (pullback f₁ f₂)).ι ⋙ (tensor (pullback f₁ f₂)).flip.obj E.obj ⊣ H) :
    H.obj (P.obj (IntegralTransform.structureObj Y₂)).obj ≅
      properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E :=
  let hp := isQcqsHom_snd_of_isProperHom f₁ f₂ hS' hf₁ hf₂
  let eP : (Dqc Y₂).ι ⋙ P ≅ Duality.upperTimes (pullback.snd f₁ f₂) hp :=
    (adjP.restrictFullyFaithful (iC := 𝟭 _) (iD := (Dqc Y₂).ι) (Functor.FullyFaithful.id _)
      (ObjectProperty.fullyFaithfulι _)
      (Functor.leftUnitor _ ≪≫ ((Dqc Y₂).liftCompιIso _ _).symm)
      (Functor.rightUnitor _).symm).rightAdjointUniq (Duality.upperTimesAdj _ hp)
  H.mapIso ((Dqc _).ι.mapIso (eP.app (IntegralTransform.structureQcObj Y₂))) ≪≫
    (adjH.rightAdjointUniq (adjZ.comp (tensorSheafHomAdj E.obj))).app _

end FourierMukai.BaseChange
