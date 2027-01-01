/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.ProperProjections
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.Defs
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.NoetherianPermanence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Basic
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.AdjointKernel
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.FourierMukaiKernel
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.PartnersEquivalence
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.RelativelyPerfectFree
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.CubeComposition
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.IsoTransport
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Locality

/-!
# Kernels of equivalences

Let `f_i : Y_i ⟶ S'` be proper morphisms to a Noetherian algebraic space.  A kernel `K` whose
integral transform is an equivalence on `D^b_coh` is relatively perfect over each `Y_i`, and so is
the kernel `K^r = 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` of the right adjoint.  So every Fourier–Mukai kernel
satisfies the hypotheses of the results on singularity categories, among them the kernel of the
identity functor of a proper morphism.

## Main results

* `DCAG.Examples.isRelPerfOver_of_isFourierMukaiKernel`
* `DCAG.Examples.isRelPerfOver_rightAdjointKernel_of_isFourierMukaiKernel`
* `DCAG.Examples.isRelPerfOver_diagKernel`: the kernel of the identity functor.

### Hypotheses shown to hold together

* [Lan26g, Theorem 1.5, Propositions 1.6 and 1.8, Corollary 1.7, Setup 4.2, Lemmas 4.3, 4.4, 4.10
  and 5.6, Theorem 6.1, Propositions 6.2 and 6.4, Corollary 6.3]: a kernel in `D^b_coh` that is
  relatively perfect over both factors, together with the kernel of the right adjoint.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*.
* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  Remark 2.7 and Proposition 9.3.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.IntegralTransform DCAG.Invariance DCAG.RelativelyPerfect
open DCAG.BaseChange (properRightAdjointKernel qcSymmTransform qcTransform)

namespace DCAG.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
  {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- Let `f_i : Y_i ⟶ S'` be proper morphisms to a Noetherian algebraic space.  A Fourier–Mukai
kernel is relatively perfect over each `Y_i`. -/
theorem isRelPerfOver_of_isFourierMukaiKernel (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : Invariance.IsFourierMukaiKernel f₁ f₂ K) : IsRelPerfOverFst f₁ f₂ K ∧
      IsRelPerfOverSnd f₁ f₂ K :=
  Invariance.isRelPerfOver_of_isEquivalenceOn_dbCoh hS' hf₁ hf₂ hK.dbCoh hK.isEquivalenceOn

/-- Let `f_i : Y_i ⟶ S'` be proper morphisms to a Noetherian algebraic space and `K` a
Fourier–Mukai kernel.  The kernel `K^r = 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` of the right adjoint of `Φ_K` is
relatively perfect over each `Y_i`: this right adjoint is an equivalence. -/
theorem isRelPerfOver_rightAdjointKernel_of_isFourierMukaiKernel (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) {K : (Dqc (pullback f₁ f₂)).FullSubcategory}
    (hK : Invariance.IsFourierMukaiKernel f₁ f₂ K.obj)
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) :
    IsRelPerfOverFst f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ K).obj ∧
      IsRelPerfOverSnd f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ K).obj := by
  have hY₁ := BaseChange.isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hV := BaseChange.isNoetherianSpace_of_isProperHom (pullback.snd f₂ f₁) hY₁
    (BaseChange.isProperHom_snd hf₂)
  have hK₂ := (isRelPerfOver_of_isFourierMukaiKernel hS' hf₁ hf₂ hK).2
  refine ⟨?_, BaseChange.isRelPerfOverSnd_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ K
    hK.dbCoh.2 hK₂ _ adjZ⟩
  let Kr := properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ K
  let σ := pullbackSymmetry f₂ f₁
  obtain ⟨hadj, hKr⟩ := BaseChange.exists_adjunction_rightAdjointKernel f₁ f₂ hS' hf₁
    hf₂ K hK.dbCoh.2 hK₂ (DCAG.BaseChange.isQcqsHom_snd_of_isProperHom f₁ f₂ hS' hf₁ hf₂)
    adjZ
  obtain ⟨adj⟩ := hadj (qcTransform f₁ f₂ hS' hf₁ hf₂ K) (qcSymmTransform f₁ f₂ hS' hf₁ hf₂ Kr)
    (BaseChange.transformCompιIso _ _ _ _ _) (BaseChange.transformCompιIso _ _ _ _ _)
  have hF : (qcTransform f₁ f₂ hS' hf₁ hf₂ K).IsEquivalence :=
    (hK.isEquivalenceOn_dqc hS' hf₁ hf₂).2
  have := adj.isEquivalence_right_of_isEquivalence_left
  -- the right adjoint is the transform from `Y₂` to `Y₁` with kernel `σ^*K^r`
  have hG : IsEquivalenceOn (Dqc Y₂) (Dqc Y₁) (transformOver f₂ f₁ ((pull σ.hom).obj Kr.obj)) :=
    Openness.isEquivalenceOn_dqc_of_iso (qcSymmTransform f₁ f₂ hS' hf₁ hf₂ Kr)
      (BaseChange.transformCompιIso _ _ _ _ _ ≪≫
        Functor.isoWhiskerLeft (Dqc Y₂).ι (spanTransformIsoTransformOverSymm f₁ f₂ Kr.obj).symm)
  have h := Invariance.isRelPerfOverSnd_of_isEquivalenceOn_dqc f₂ f₁ hS' hY₂ hY₁ hf₂
    (BaseChange.dminusCoh_of_isPseudoCoherent hV
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS σ.hom _ Kr.property)
      (isPseudoCoherent_smallEtaleDerivedModulePullback σ.hom _ hKr.2)) hG
  exact RelativelyPerfect.isRelativelyPerfect_of_iso (Openness.pullInvPullIso σ Kr.obj)
    (Openness.isRelativelyPerfect_pull_of_isoSquare (pullback.snd f₂ f₁) (pullback.fst f₁ f₂)
      σ.symm (Iso.refl Y₁) (by simp [σ]) h)

/-- Let `f : Y ⟶ S'` be a proper morphism to a Noetherian algebraic space.  The kernel `RΔ_*𝒪_Y` of
the identity functor lies in `D^b_coh`; it and the kernel of the right adjoint are relatively
perfect over both factors. -/
theorem isRelPerfOver_diagKernel (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    {Q : D B S hS (pullback f₁ f₁) ⥤ (Dqc (pullback f₁ f₁)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₁)).ι ⊣ Q) :
    ∃ hK : DbCoh _ (IntegralTransform.diagKernel f₁),
      (IsRelPerfOverFst f₁ f₁ (IntegralTransform.diagKernel f₁) ∧
        IsRelPerfOverSnd f₁ f₁ (IntegralTransform.diagKernel f₁)) ∧
      IsRelPerfOverFst f₁ f₁
        (properRightAdjointKernel f₁ f₁ hS' hf₁ hf₁ adjZ ⟨_, hK.1.2⟩).obj ∧
      IsRelPerfOverSnd f₁ f₁
        (properRightAdjointKernel f₁ f₁ hS' hf₁ hf₁ adjZ ⟨_, hK.1.2⟩).obj :=
  have h := IsFourierMukaiKernel.diagKernel hS' hf₁
  ⟨h.dbCoh, isRelPerfOver_of_isFourierMukaiKernel hS' hf₁ hf₁ h,
    isRelPerfOver_rightAdjointKernel_of_isFourierMukaiKernel hS' hf₁ hf₁
      (K := ⟨_, h.dbCoh.1.2⟩) h adjZ⟩

end DCAG.Examples
