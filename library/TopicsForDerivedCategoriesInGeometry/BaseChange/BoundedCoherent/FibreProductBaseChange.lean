/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.NoetherianBaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.IsoTransport

/-!
# Noetherian base change of relative perfectness for arbitrary fibre products

[GL26, Corollary 6.18] concerns the chosen fibre products $Y_1 \times_{S'} Y_2$ and
$(Y_1 \times_{S'} T) \times_T (Y_2 \times_{S'} T)$. This file states it for any fibre products $Z$
of $Y_1$ and $Y_2$, $U$ of $Y_1$ and $T$, and $W$ of $Z$ and $U$ over $Y_1$.

## Main results

* `DCAG.BaseChange.isRelativelyPerfect_pull_of_isPullback_of_isNoetherianSpace`

## References

* [GL26, Corollary 6.18]

## Tags

relatively perfect complex, base change
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.IntegralTransform DCAG.RelativelyPerfect

universe u

namespace DCAG.BaseChange

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let $t \colon T \to S'$ be a morphism of Noetherian algebraic spaces and $f_1$, $f_2$ proper
morphisms to $S'$ with $f_2$ flat. Let $Z = Y_1 \times_{S'} Y_2$, $U = Y_1 \times_{S'} T$ and
$W = Z \times_{Y_1} U$, with projections $q \colon W \to Z$ and $s \colon W \to U$. If $K$ on $Z$ is
relatively perfect over $Y_1$, then $\mathbf{L}q^*K$ is relatively perfect over $U$. For the chosen
fibre products this is [GL26, Corollary 6.18]. -/
theorem isRelativelyPerfect_pull_of_isPullback_of_isNoetherianSpace
    {S' T Y₁ Y₂ Z U W : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'} {t : T ⟶ S'}
    {z₁ : Z ⟶ Y₁} {z₂ : Z ⟶ Y₂} {u₁ : U ⟶ Y₁} {u₂ : U ⟶ T} {q : W ⟶ Z} {s : W ⟶ U}
    (hZ : IsPullback z₁ z₂ f₁ f₂) (hU : IsPullback u₁ u₂ f₁ t) (hW : IsPullback q s z₁ u₁)
    (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS Z}
    (hK : IsRelativelyPerfect z₁ K) : IsRelativelyPerfect s ((pull q).obj K) := by
  let c : pullback f₁ f₂ ≅ Z := hZ.isoPullback.symm
  let a : pullback f₁ t ≅ U := hU.isoPullback.symm
  have hc : c.hom ≫ z₁ = pullback.fst f₁ f₂ := hZ.isoPullback_inv_fst
  have h₁ : IsRelPerfOverFst f₁ f₂ ((pull c.hom).obj K) := by
    have h := isRelativelyPerfect_pull_comp c.hom z₁ (Openness.isFlatHom_of_iso c) hK
    rwa [hc] at h
  have h₂ := isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ h₁
  have sq : IsPullback (cubeMap f₁ f₂ t ≫ c.hom)
      (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t) ≫ a.hom) z₁ u₁ :=
    (isPullback_cubeMap_fst f₁ f₂ t).of_iso (Iso.refl _) c a (Iso.refl _) (by simp) (by simp)
      (by simpa using hc.symm) ((Category.comp_id _).trans hU.isoPullback_inv_fst.symm)
  let r := sq.isoIsPullback _ _ hW
  have hr : r.hom ≫ q = cubeMap f₁ f₂ t ≫ c.hom := sq.isoIsPullback_hom_fst _ _ hW
  refine isRelativelyPerfect_of_pull s a.hom r.hom _ (sq.isoIsPullback_hom_snd _ _ hW)
    (Openness.isFlatHom_of_iso a) (Openness.isFlatHom_of_iso r) (Openness.isSurjective_of_iso r)
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS q K hK.1) ?_
  exact isRelativelyPerfect_of_iso ((pullComp B S hS (cubeMap f₁ f₂ t) c.hom).symm.app K ≪≫
    eqToIso (by rw [hr]) ≪≫ (pullComp B S hS r.hom q).app K) h₂

end DCAG.BaseChange
