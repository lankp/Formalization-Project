/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.QuasiExcellent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.IteratedKernel
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.GermIndependence
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Transport

/-!
# Étale base change of the singular Fourier–Mukai loci

Let `f_i : Y_i ⟶ S'` be proper flat morphisms to a Noetherian algebraic space, and let
`E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` and the kernel `E_R = 𝐑𝓗om(E, p₂^!𝒪_{Y₂})` of the right adjoint of `Φ_E`
be relatively perfect over each `Y_i`.  This is the *adjoint situation* ([Lan26g, Setup 4.2]). Let
`t : T ⟶ S'` be an étale morphism of Noetherian algebraic spaces.  The base change `E_T` over `T` is
in the adjoint situation too, and its loci are the preimages of those of `E` under
`|t| : |T| ⟶ |S'|`.

## Main results

* `DCAG.SingularityCategory.isRelPerfOver_baseChange_of_isEtale`: `E_T` and `(E_T)_R` are
  relatively perfect over each `Y_i ×_{S'} T`.
* `DCAG.SingularityCategory.preimage_fullyFaithfulLocus_eq`, `…preimage_equivalenceLocus_eq`: the
  loci of `E_T` are the preimages (Proposition 6.4).

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Proposition 6.4.
* [GL26, Lemma 9.2, Corollary 6.18, Theorem 6.16].

## Tags

Fourier–Mukai locus, étale base change, singularity category
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open AlgebraicSpace DCAG.BaseChange DCAG.IntegralTransform
  DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' T Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
  (f₂ : Y₂ ⟶ S') (t : T ⟶ S') (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
  (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)

section Kernel

variable {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K) (h₁ : IsRelPerfOverFst f₁ f₂ K)
  (h₂ : IsRelPerfOverSnd f₁ f₂ K)

include hS' hT hf₁ hf₂ hfl₂ hK h₁ in
/-- The base change `K_T` of a kernel `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)` relatively perfect over `Y₁`,
along a morphism `t : T ⟶ S'` of Noetherian algebraic spaces, lies in `D^b_coh`. -/
theorem dbCoh_baseChangeKernel_of_isNoetherianSpace : DbCoh _
    (IntegralTransform.baseChangeKernel f₁ f₂ t K) :=
  dbCoh_iff.2 ⟨RelativelyPerfect.dbqc_of_isRelativelyPerfect _
    (isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ h₁),
    isPseudoCoherent_smallEtaleDerivedModulePullback _ _ hK.isPseudoCoherent⟩

/-- **Germs of `T` and germs of `S'`.**  Let `t : T ⟶ S'` be étale, `s` an étale germ of `(T, p)`,
and `s ≫ t` the induced étale germ of `(S', |t|(p))`.  The functors on singularity categories of
`K_T` at `s` and of `K` at `s ≫ t` are fully faithful at the same time, and equivalences at the same
time. -/
theorem germTransformSg_comp_iff (ht : IsEtale B S hS t.hom) {p : Pts T} (s : EtaleGerm T p) :
    ((germTransformSg (pullback.snd f₁ t) (pullback.snd f₂ t) hT (isProperHom_snd hf₁)
            (isFlatHom_snd f₁ t hfl₁) (isProperHom_snd hf₂) (isFlatHom_snd f₂ t hfl₂)
            (dbCoh_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ hK h₁)
            (isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂
              h₁)
            (isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hfl₁ hf₂
              h₂) s).Full ∧
          (germTransformSg (pullback.snd f₁ t) (pullback.snd f₂ t) hT (isProperHom_snd hf₁)
            (isFlatHom_snd f₁ t hfl₁) (isProperHom_snd hf₂) (isFlatHom_snd f₂ t hfl₂)
            (dbCoh_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ hK h₁)
            (isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂
              h₁)
            (isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hfl₁ hf₂
              h₂) s).Faithful ↔
        (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ (s.comp t ht)).Full ∧
          (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ (s.comp t ht)).Faithful) ∧
      ((germTransformSg (pullback.snd f₁ t) (pullback.snd f₂ t) hT (isProperHom_snd hf₁)
            (isFlatHom_snd f₁ t hfl₁) (isProperHom_snd hf₂) (isFlatHom_snd f₂ t hfl₂)
            (dbCoh_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ hK h₁)
            (isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂
              h₁)
            (isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hfl₁ hf₂
              h₂) s).IsEquivalence ↔
        (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ (s.comp t ht)).IsEquivalence) := by
  have hU := s.isNoetherianSpace_localSpace hT
  have hq := (s.comp t ht).isQuasiAffineHom_localHom hS'.2.1
  have hq' : AlgebraicSpace.IsQuasiAffineHom (s.localHom ≫ t) := s.localHom_comp t ht ▸ hq
  have a := fibreTransformSg_comp_iff f₁ f₂ t s.localHom hS' hT hU
    (s.isQuasiAffineHom_localHom hT.2.1) hq' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂
    (dbCoh_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ hK h₁)
    (isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ h₁)
    (isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ h₂)
  have b := fibreTransformSg_congr f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ (s.localHom_comp t ht) hU hq
    hq'
  simp only [germTransformSg_eq]
  exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩

end Kernel

section Setup

variable (E : (Dqc (pullback f₁ f₂)).FullSubcategory) (hE : DbCoh _ E.obj)
  (hE₁ : IsRelPerfOverFst f₁ f₂ E.obj) (hE₂ : IsRelPerfOverSnd f₁ f₂ E.obj)
  {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
  (hR₁ : IsRelPerfOverFst f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)
  (hR₂ : IsRelPerfOverSnd f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)

include hfl₁ hfl₂ hE hE₁ hE₂ hR₁ hR₂ in
/-- **The adjoint situation after étale base change.**  In the adjoint situation let `t : T ⟶ S'` be
étale with `T` Noetherian.  Then `T` is quasi-excellent if `S'` is, `E_T` lies in `D^b_coh` and is
relatively perfect over each `Y_i ×_{S'} T`, and so is the kernel `(E_T)_R` of the right adjoint of
`Φ_{E_T}`.
-/
theorem isRelPerfOver_baseChange_of_isEtale (ht : IsEtale B S hS t.hom)
    (hqe : IsQuasiExcellentSpace S')
    {QT : D B S hS (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)) ⥤
      (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).FullSubcategory}
    (adjZT : (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).ι ⊣ QT) :
    IsQuasiExcellentSpace T ∧ DbCoh _ (IntegralTransform.baseChangeKernel f₁ f₂ t E.obj) ∧
      (IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
        (IntegralTransform.baseChangeKernel f₁ f₂ t E.obj) ∧
        IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
          (IntegralTransform.baseChangeKernel f₁ f₂ t E.obj)) ∧
      IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
          (properRightAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hT
            (isProperHom_snd hf₁) (isProperHom_snd hf₂) adjZT
            ((pullQc (cubeMap f₁ f₂ t)).obj E)).obj ∧
        IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
          (properRightAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hT
            (isProperHom_snd hf₁) (isProperHom_snd hf₂) adjZT
            ((pullQc (cubeMap f₁ f₂ t)).obj E)).obj :=
  ⟨hqe.of_isEtale t ht,
    dbCoh_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ hE hE₁,
    ⟨isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ hE₁,
      isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hE₂⟩,
    BaseChange.isRelPerfOver_rightAdjointKernel_baseChange f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ E hE hE₂
      adjZ hR₁ hR₂ adjZT⟩

include hT hfl₁ hfl₂ hE hE₁ hE₂ hR₁ hR₂ in
/-- **Proposition 6.4** (`prop:base_change`), full faithfulness: in the adjoint situation with `S'`
quasi-excellent let `t : T ⟶ S'` be an étale morphism of Noetherian algebraic spaces.  Then
`|t|⁻¹(fm_sg(E)) = fm_sg(E_T)`.

Source statement: "Assume \Cref{setup:relatively_perfect_adjoint_pair}. For any \'{e}tale morphism
$t\colon S^\prime \to S$ of Noetherian algebraic spaces,
$|t|^{-1}(\operatorname{fm}_{\operatorname{sg}}(E)) = \operatorname{fm}_{\operatorname{sg}}(E_t)$
and $|t|^{-1}(\operatorname{FM}_{\operatorname{sg}}(E)) =
\operatorname{FM}_{\operatorname{sg}}(E_t)$." The variable `adjZ` is a choice of the coherator.
Proposition 1.8 (`introprop:base_change`) of the introduction is the same statement. -/
@[paper Lan26g "prop:base_change" "(fully faithful)",
  paper Lan26g "introprop:base_change" "(fully faithful)"]
theorem preimage_fullyFaithfulLocus_eq (ht : IsEtale B S hS t.hom)
    (hqe : IsQuasiExcellentSpace S') :
    ptsMap t ⁻¹' fullyFaithfulLocus f₁ f₂ E.obj =
      fullyFaithfulLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
        (IntegralTransform.baseChangeKernel f₁ f₂ t E.obj) := by
  -- an étale presentation `s : U ⟶ T` by an affine scheme
  obtain ⟨U, s, -, hs, hsurj⟩ := RelativelyPerfect.exists_affine_etale_chart T hT.1
  -- the adjoint situation for `E_T`
  have hWT := isNoetherianSpace_of_isProperHom (pullback.snd (pullback.snd f₁ t)
    (pullback.snd f₂ t)) (isNoetherianSpace_of_isProperHom _ hT (isProperHom_snd hf₂))
    (isProperHom_snd (isProperHom_snd hf₁))
  obtain ⟨hqT, hKT, ⟨h₁T, h₂T⟩, hR₁T, hR₂T⟩ := isRelPerfOver_baseChange_of_isEtale f₁ f₂ t hS' hT
    hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ ht hqe (coheratorAdj _ hWT.1 hWT.2.1)
  refine Set.ext fun p ↦ ?_
  -- a point `u` of `U` over `p` gives étale germs of `(T, p)` and of `(S', |t|(p))`
  obtain ⟨u, hu⟩ := hsurj p
  let g : EtaleGerm T p := ⟨U, s, hs, pointsEquivScheme B S hS U u,
    (congrArg _ (Equiv.symm_apply_apply _ _)).trans hu⟩
  have hg := (germTransformSg_comp_iff f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ ht g).1
  have a := forall_germ_full_and_faithful_iff_mem_fullyFaithfulLocus f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂
    E hE hE₁ hE₂ adjZ hR₁ hR₂ hqe (ptsMap t p)
  have b := forall_germ_full_and_faithful_iff_mem_fullyFaithfulLocus (pullback.snd f₁ t)
    (pullback.snd f₂ t) hT (isProperHom_snd hf₁) (isFlatHom_snd f₁ t hfl₁) (isProperHom_snd hf₂)
    (isFlatHom_snd f₂ t hfl₂) ((pullQc (cubeMap f₁ f₂ t)).obj E) hKT h₁T h₂T _ hR₁T hR₂T hqT p
  exact ⟨fun h ↦ (mem_fullyFaithfulLocus_iff (pullback.snd f₁ t) (pullback.snd f₂ t) hT
      (isProperHom_snd hf₁) (isFlatHom_snd f₁ t hfl₁) (isProperHom_snd hf₂)
      (isFlatHom_snd f₂ t hfl₂) hKT h₁T h₂T).2 ⟨g, hg.2 (a.2 h (g.comp t ht))⟩,
    fun h ↦ (mem_fullyFaithfulLocus_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).2
      ⟨g.comp t ht, hg.1 (b.2 h g)⟩⟩

include hT hfl₁ hfl₂ hE hE₁ hE₂ hR₁ hR₂ in
/-- **Proposition 6.4** (`prop:base_change`), equivalences: in the adjoint situation with `S'`
quasi-excellent let `t : T ⟶ S'` be an étale morphism of Noetherian algebraic spaces.  Then
`|t|⁻¹(FM_sg(E)) = FM_sg(E_T)`.  The source statement is quoted at `preimage_fullyFaithfulLocus_eq`.
-/
@[paper Lan26g "prop:base_change" "(equivalence)",
  paper Lan26g "introprop:base_change" "(equivalence)"]
theorem preimage_equivalenceLocus_eq (ht : IsEtale B S hS t.hom)
    (hqe : IsQuasiExcellentSpace S') :
    ptsMap t ⁻¹' equivalenceLocus f₁ f₂ E.obj =
      equivalenceLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
        (IntegralTransform.baseChangeKernel f₁ f₂ t E.obj) := by
  -- an étale presentation `s : U ⟶ T` by an affine scheme
  obtain ⟨U, s, -, hs, hsurj⟩ := RelativelyPerfect.exists_affine_etale_chart T hT.1
  -- the adjoint situation for `E_T`
  have hWT := isNoetherianSpace_of_isProperHom (pullback.snd (pullback.snd f₁ t)
    (pullback.snd f₂ t)) (isNoetherianSpace_of_isProperHom _ hT (isProperHom_snd hf₂))
    (isProperHom_snd (isProperHom_snd hf₁))
  obtain ⟨hqT, hKT, ⟨h₁T, h₂T⟩, hR₁T, hR₂T⟩ := isRelPerfOver_baseChange_of_isEtale f₁ f₂ t hS' hT
    hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ ht hqe (coheratorAdj _ hWT.1 hWT.2.1)
  refine Set.ext fun p ↦ ?_
  -- a point `u` of `U` over `p` gives étale germs of `(T, p)` and of `(S', |t|(p))`
  obtain ⟨u, hu⟩ := hsurj p
  let g : EtaleGerm T p := ⟨U, s, hs, pointsEquivScheme B S hS U u,
    (congrArg _ (Equiv.symm_apply_apply _ _)).trans hu⟩
  have hg := (germTransformSg_comp_iff f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ ht g).2
  have a := forall_germ_isEquivalence_iff_mem_equivalenceLocus f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂
    E hE hE₁ hE₂ adjZ hR₁ hR₂ hqe (ptsMap t p)
  have b := forall_germ_isEquivalence_iff_mem_equivalenceLocus (pullback.snd f₁ t)
    (pullback.snd f₂ t) hT (isProperHom_snd hf₁) (isFlatHom_snd f₁ t hfl₁) (isProperHom_snd hf₂)
    (isFlatHom_snd f₂ t hfl₂) ((pullQc (cubeMap f₁ f₂ t)).obj E) hKT h₁T h₂T _ hR₁T hR₂T hqT p
  exact ⟨fun h ↦ (mem_equivalenceLocus_iff (pullback.snd f₁ t) (pullback.snd f₂ t) hT
      (isProperHom_snd hf₁) (isFlatHom_snd f₁ t hfl₁) (isProperHom_snd hf₂)
      (isFlatHom_snd f₂ t hfl₂) hKT h₁T h₂T).2 ⟨g, hg.2 (a.2 h (g.comp t ht))⟩,
    fun h ↦ (mem_equivalenceLocus_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).2
      ⟨g.comp t ht, hg.1 (b.2 h g)⟩⟩

end Setup

end DCAG.SingularityCategory
