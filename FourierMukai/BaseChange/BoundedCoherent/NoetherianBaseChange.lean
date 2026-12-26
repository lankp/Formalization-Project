/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.BoundedCoherent.QuasiAffineBaseChange
public import FourierMukai.AlgebraicSpace.Points.QuasiAffine
public import FourierMukai.Statements.Notions

/-!
# GL26 Corollary 6.18: Noetherian base change for relative perfectness

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.

**Corollary 6.18** (`cor:noetherian_base_change_for_relative_perfectness`): let `t : T ⟶ S` be
a morphism of Noetherian algebraic spaces and `f₁ : Y₁ ⟶ S`, `f₂ : Y₂ ⟶ S` proper morphisms with
`f₂` (resp. `f₁`) flat, and consider the cube (`diag:fm_cube_pullback`) obtained by base change
along `t`.  Let `K ∈ D_qc(Y₁ ×_S Y₂)` be relatively perfect over `Y₁` (resp. over `Y₂`).  Then
`L(t')^*K` is relatively perfect over `Y₁ ×_S T` (resp. over `Y₂ ×_S T`).

## Main results

* `isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace`,
  `isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace`: **Corollary 6.18**, as stated in GL26,
  over `Y₁` and over `Y₂`.
* `isRelPerfOver_baseChangeKernel_of_isNoetherianSpace`: the two cases together, with
  `K ∈ D_qc`.
* `isRelPerfOverFst_baseChangeKernel_of_cover`, `isRelPerfOverSnd_baseChangeKernel_of_cover`:
  relative perfectness of the base-changed kernel is local on `T` for flat surjective morphisms
  `s : U ⟶ T`.
* `isNoetherianSpace_yonedaSpace_of_isEtale`: an affine scheme étale over a Noetherian algebraic
  space is a Noetherian algebraic space (Stacks 03E8).

## Implementation notes

### Proof

As in GL26, choose an étale surjective `s : U ⟶ T` from an affine scheme
(`RelativelyPerfect.exists_affine_etale_chart`, Stacks 03H6); `s ≫ t` is quasi-affine by Lemma 2.19
(`AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine`), `S` being quasi-separated, and `U` is
Noetherian, so `L((s ≫ t)')^*K` is relatively perfect over `Y_i ×_S U` by the quasi-affine case
(`isRelPerfOverFst_baseChangeKernel`, `isRelPerfOverSnd_baseChangeKernel`: Theorem 6.16, (1) ⇒ (2)).

Then, as in GL26, the square

```
Y₁ ×_S Y₂ ×_S U ⟶ Y₁ ×_S Y₂ ×_S T
       |                  |
   Y₁ ×_S U     ⟶     Y₁ ×_S T
```

is cartesian (both cubes have cartesian faces over `Y₁`, `isPullback_cubeMap_fst`) and its lower
arrow is the base change of `s`, hence flat and surjective; so Proposition 4.6
(`RelativelyPerfect.isRelativelyPerfect_of_pull_of_isPullback`,
`prop:relative_perfect_smooth_locality_descent`) applies.

The proof uses Lemma 4.4 for quasi-affine morphisms
(`RelativelyPerfect.pushReflectsBounded_of_isQuasiAffineHom`),
`RelativelyPerfect.isRelativelyPerfect_of_pull_of_isPullback`, the results of
`FourierMukai/BaseChange/BoundedCoherent/QuasiAffineBaseChange.lean` and AxiomMath's
`AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine`.

### Non-vacuity

`FourierMukaiExamples/BaseChange/BoundedCoherent.lean`.

## References

* [GL26] Corollary 6.18.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03E8, 03H6.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Space hiding yonedaSpace

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **An affine scheme étale over a Noetherian algebraic space is a Noetherian algebraic space**
(Stacks 03E8: local Noetherianity holds on every étale chart; affine schemes are quasi-compact
and quasi-separated, `AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine`). -/
theorem isNoetherianSpace_yonedaSpace_of_isEtale
    {T : AlgebraicSpaces B S hS} (hT : IsNoetherianSpace T) (U : BigFppfOver B S hS)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U)) (s : yonedaSpace B S hS U ⟶ T)
    (hs : IsEtale B S hS s.hom) : IsNoetherianSpace (yonedaSpace B S hS U) :=
  ⟨isQuasiCompactSpace_yoneda_of_isAffine B S hS _ hU,
    (AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS)
      B.contains_terminal _ hU,
    hasEtaleLocalProperty_of_representable B S hS _
      (fun W : Scheme.{u} ↦ IsLocallyNoetherian W) _ (Iso.refl _)
      ((exists_atlas_iff_forall_etale B S hS T.1 (fun W : Scheme.{u} ↦ IsLocallyNoetherian W)
        T.2).1 hT.2.2 U s.hom ((isEtale_iff_presheaf_of_yoneda B S hS s.hom).1 hs))⟩

/-! ### The étale-local step -/

section Cover

variable {S' Y₁ Y₂ T U : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')
    (s : U ⟶ T)

/-- The morphism `Y ×_{S'} U ⟶ Y ×_{S'} T` induced by `s : U ⟶ T`. -/
def pullbackMapOfComp {Y : AlgebraicSpaces B S hS} (f : Y ⟶ S') :
    pullback f (s ≫ t) ⟶ pullback f t :=
  pullback.lift (pullback.fst f (s ≫ t)) (pullback.snd f (s ≫ t) ≫ s)
    (by rw [Category.assoc]; exact pullback.condition)

/-- `Y ×_{S'} U ⟶ Y ×_{S'} T` is the base change of `s : U ⟶ T` along `Y ×_{S'} T ⟶ T`. -/
theorem isPullback_pullbackMapOfComp {Y : AlgebraicSpaces B S hS} (f : Y ⟶ S') :
    IsPullback (pullbackMapOfComp t s f) (pullback.snd f (s ≫ t)) (pullback.snd f t) s :=
  IsPullback.of_right
    (by rw [pullbackMapOfComp, pullback.lift_fst]; exact IsPullback.of_hasPullback f (s ≫ t))
    (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f t)

/-- **Relative perfectness over `Y₁ ×_{S'} T` of the base-changed kernel is local on `T` for the
flat topology**: for `s : U ⟶ T` flat and surjective and `K ∈ D_qc(Y₁ ×_{S'} Y₂)`, if
`L((s ≫ t)')^*K` is relatively perfect over `Y₁ ×_{S'} U`, then `L(t')^*K` is relatively perfect
over `Y₁ ×_{S'} T`.

Proposition 4.6 (`RelativelyPerfect.isRelativelyPerfect_of_pull_of_isPullback`) for the cartesian
square with vertices `Y₁ ×_{S'} Y₂ ×_{S'} U`, `Y₁ ×_{S'} Y₂ ×_{S'} T`, `Y₁ ×_{S'} U`, `Y₁ ×_{S'} T`,
which is cartesian because the faces of the two cubes over `Y₁` are (`isPullback_cubeMap_fst`). -/
theorem isRelPerfOverFst_baseChangeKernel_of_cover (hsfl : IsFlatHom s)
    (hssurj : IsSurjective B S hS s.hom) {K : D B S hS (pullback f₁ f₂)} (hK : Dqc _ K)
    (h : IsRelPerfOverFst (pullback.snd f₁ (s ≫ t)) (pullback.snd f₂ (s ≫ t))
      (IntegralTransform.baseChangeKernel f₁ f₂ (s ≫ t) K)) :
    IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
      (IntegralTransform.baseChangeKernel f₁ f₂ t K) := by
  have ha := isPullback_pullbackMapOfComp t s f₁
  let q := (isPullback_cubeMap_fst f₁ f₂ t).lift (cubeMap f₁ f₂ (s ≫ t))
    (pullback.fst (pullback.snd f₁ (s ≫ t)) (pullback.snd f₂ (s ≫ t)) ≫ pullbackMapOfComp t s f₁)
    (by
      rw [Category.assoc, pullbackMapOfComp, pullback.lift_fst]
      exact (isPullback_cubeMap_fst f₁ f₂ (s ≫ t)).w)
  have hq₁ : q ≫ cubeMap f₁ f₂ t = cubeMap f₁ f₂ (s ≫ t) := IsPullback.lift_fst _ _ _ _
  have sq : IsPullback q (pullback.fst (pullback.snd f₁ (s ≫ t)) (pullback.snd f₂ (s ≫ t)))
      (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) (pullbackMapOfComp t s f₁) :=
    IsPullback.of_right
      (by
        rw [hq₁, pullbackMapOfComp, pullback.lift_fst]
        exact isPullback_cubeMap_fst f₁ f₂ (s ≫ t))
      (IsPullback.lift_snd _ _ _ _) (isPullback_cubeMap_fst f₁ f₂ t)
  refine isRelativelyPerfect_of_pull_of_isPullback _ _ sq
    (IntegralTransform.isFlatHom_of_isPullback ha.flip hsfl)
    (isSurjective_of_isPullback B S hS ha.flip hssurj)
      (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ K hK)
      ?_
  exact isRelativelyPerfect_of_iso
    (eqToIso (by rw [hq₁]; rfl) ≪≫ (pullComp B S hS q (cubeMap f₁ f₂ t)).app K) h

/-- **Relative perfectness over `Y₂ ×_{S'} T` of the base-changed kernel is local on `T` for the
flat topology**; as `isRelPerfOverFst_baseChangeKernel_of_cover`, for the faces of the cubes over
`Y₂` (`isPullback_cubeMap_snd`). -/
theorem isRelPerfOverSnd_baseChangeKernel_of_cover (hsfl : IsFlatHom s)
    (hssurj : IsSurjective B S hS s.hom) {K : D B S hS (pullback f₁ f₂)} (hK : Dqc _ K)
    (h : IsRelPerfOverSnd (pullback.snd f₁ (s ≫ t)) (pullback.snd f₂ (s ≫ t))
      (IntegralTransform.baseChangeKernel f₁ f₂ (s ≫ t) K)) :
    IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
      (IntegralTransform.baseChangeKernel f₁ f₂ t K) := by
  have ha := isPullback_pullbackMapOfComp t s f₂
  let q := (isPullback_cubeMap_snd f₁ f₂ t).lift (cubeMap f₁ f₂ (s ≫ t))
    (pullback.snd (pullback.snd f₁ (s ≫ t)) (pullback.snd f₂ (s ≫ t)) ≫ pullbackMapOfComp t s f₂)
    (by
      rw [Category.assoc, pullbackMapOfComp, pullback.lift_fst]
      exact (isPullback_cubeMap_snd f₁ f₂ (s ≫ t)).w)
  have hq₁ : q ≫ cubeMap f₁ f₂ t = cubeMap f₁ f₂ (s ≫ t) := IsPullback.lift_fst _ _ _ _
  have sq : IsPullback q (pullback.snd (pullback.snd f₁ (s ≫ t)) (pullback.snd f₂ (s ≫ t)))
      (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) (pullbackMapOfComp t s f₂) :=
    IsPullback.of_right
      (by
        rw [hq₁, pullbackMapOfComp, pullback.lift_fst]
        exact isPullback_cubeMap_snd f₁ f₂ (s ≫ t))
      (IsPullback.lift_snd _ _ _ _) (isPullback_cubeMap_snd f₁ f₂ t)
  refine isRelativelyPerfect_of_pull_of_isPullback _ _ sq
    (IntegralTransform.isFlatHom_of_isPullback ha.flip hsfl)
    (isSurjective_of_isPullback B S hS ha.flip hssurj)
      (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ K hK)
      ?_
  exact isRelativelyPerfect_of_iso
    (eqToIso (by rw [hq₁]; rfl) ≪≫ (pullComp B S hS q (cubeMap f₁ f₂ t)).app K) h

end Cover

/-! ### Corollary 6.18 -/

section Corollary

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **Corollary 6.18, over `Y₁`** (`cor:noetherian_base_change_for_relative_perfectness`): let
`t : T ⟶ S'` be a morphism of Noetherian algebraic spaces, `f₁ : Y₁ ⟶ S'` proper and
`f₂ : Y₂ ⟶ S'` proper and flat.  If `K` is relatively perfect over `Y₁`, then `L(t')^*K` is
relatively perfect over `Y₁ ×_{S'} T`.  As stated in GL26. -/
theorem isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace (hS' : IsNoetherianSpace S') (hT :
    IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : IsRelPerfOverFst f₁ f₂ K) :
    IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
      (IntegralTransform.baseChangeKernel f₁ f₂ t K) := by
  obtain ⟨U, s, hU, hsét, hssurj⟩ := exists_affine_etale_chart T hT.1
  have hqa : Scheme.IsQuasiAffine ((BigFppfOver.toScheme B S hS).obj U) := by
    have := hU
    infer_instance
  exact isRelPerfOverFst_baseChangeKernel_of_cover f₁ f₂ t s
    (isFlat_of_isEtale B S hS hsét) hssurj hK.1
    (isRelPerfOverFst_baseChangeKernel
      f₁ f₂ (s ≫ t) hS'
      (isNoetherianSpace_yonedaSpace_of_isEtale hT U hU s hsét) hf₁ hf₂ hfl₂
      (AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine hS'.2.1 U hqa (s ≫ t)) hK)

/-- **Corollary 6.18, over `Y₂`** (`cor:noetherian_base_change_for_relative_perfectness`): let
`t : T ⟶ S'` be a morphism of Noetherian algebraic spaces, `f₁ : Y₁ ⟶ S'` proper and flat and
`f₂ : Y₂ ⟶ S'` proper.  If `K` is relatively perfect over `Y₂`, then `L(t')^*K` is relatively
perfect over `Y₂ ×_{S'} T`.  As stated in GL26. -/
theorem isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace (hS' : IsNoetherianSpace S') (hT :
    IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : IsRelPerfOverSnd f₁ f₂ K) :
    IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
      (IntegralTransform.baseChangeKernel f₁ f₂ t K) := by
  obtain ⟨U, s, hU, hsét, hssurj⟩ := exists_affine_etale_chart T hT.1
  have hqa : Scheme.IsQuasiAffine ((BigFppfOver.toScheme B S hS).obj U) := by
    have := hU
    infer_instance
  exact isRelPerfOverSnd_baseChangeKernel_of_cover f₁ f₂ t s
    (isFlat_of_isEtale B S hS hsét) hssurj hK.1
    (isRelPerfOverSnd_baseChangeKernel
      f₁ f₂ (s ≫ t) hS'
      (isNoetherianSpace_yonedaSpace_of_isEtale hT U hU s hsét) hf₁ hfl₁ hf₂
      (AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine hS'.2.1 U hqa (s ≫ t)) hK)

/-- **Corollary 6.18** (`cor:noetherian_base_change_for_relative_perfectness`): for `t : T ⟶ S'` a
morphism of Noetherian algebraic spaces and `f₁`, `f₂` proper with `f₂` (resp. `f₁`) flat, if
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` is relatively perfect over `Y₁` (resp. over `Y₂`), then `L(t')^*K` is
relatively perfect over `Y₁ ×_{S'} T` (resp. over `Y₂ ×_{S'} T`)
(`isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace`,
`isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace`).

Source statement: "Let $t\colon T \to S$ be a morphism of Noetherian algebraic spaces, and let
$f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be proper morphisms of algebraic spaces with $f_2$
(resp. $f_1$) flat.  Consider the commutative diagram (diag:fm_cube_pullback) obtained by base
change along $t$.  Let $K\in D_{qc}(Y_1 \times_{S} Y_2)$ be relatively perfect over $Y_1$ (resp.
over $Y_2$).  Then $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_ST$ (resp.
over $Y_2\times_ST$)." -/
@[paper GL26 "cor:noetherian_base_change_for_relative_perfectness"]
theorem isRelPerfOver_baseChangeKernel_of_isNoetherianSpace (hS' : IsNoetherianSpace S')
    (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) :
    (IsFlatHom f₂ → ∀ K : D B S hS (pullback f₁ f₂), Dqc _ K → IsRelPerfOverFst f₁ f₂ K →
        IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
          (IntegralTransform.baseChangeKernel f₁ f₂ t K)) ∧
      (IsFlatHom f₁ → ∀ K : D B S hS (pullback f₁ f₂), Dqc _ K → IsRelPerfOverSnd f₁ f₂ K →
        IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
          (IntegralTransform.baseChangeKernel f₁ f₂ t K)) :=
  ⟨fun hfl₂ _ _ hK ↦ isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT
      hf₁ hf₂ hfl₂ hK,
    fun hfl₁ _ _ hK ↦ isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT
      hf₁ hfl₁ hf₂ hK⟩

end Corollary

end FourierMukai.BaseChange
