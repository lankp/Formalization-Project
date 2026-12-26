/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.InternalHom.Basic
import FourierMukai.BaseChange.Adjoints.AdjointKernel
import FourierMukai.Equivalence.Generation
import FourierMukai.IntegralTransform.Kernels.Coherence
import FourierMukai.IntegralTransform.Kernels.Composition
import FourierMukai.IntegralTransform.Transport
import FourierMukai.Invariance.RelativelyPerfectFree
import FourierMukai.Openness.Partners

/-!
# Fourier–Mukai partnership is an equivalence relation

GL26 Remark 2.27 (`rem:FMP_is_equivalence_relation`): over a Noetherian algebraic space `S'`,
being Fourier–Mukai `S'`-partners (`AreFourierMukaiPartners`) is an equivalence relation on proper
flat morphisms to `S'`.

* Reflexive (`AreFourierMukaiPartners.refl`): the kernel `RΔ_*𝒪_Y` (Lemma 2.25), bounded coherent
  by Stacks 08GK.
* Symmetric (`AreFourierMukaiPartners.symm`): `K` is relatively perfect over `Y₂`
  (Propositions 5.6 and 6.2), so `Φ_K` has the right adjoint `Φ_{K^r}` (Proposition 9.3), an
  equivalence since `Φ_K` is one; transported to the fibre product `Y₂ ×_{S'} Y₁`, its kernel is
  bounded coherent by Remark 6.3.
* Transitive (`AreFourierMukaiPartners.trans`): `Φ_{K₂} ∘ Φ_{K₁} ≅ Φ_{K₂ ⋆ K₁}` (Lemma 2.26), and
  `K₂ ⋆ K₁ ∈ D^-_coh` (Stacks 08H4, 09J9, 0D0R) is bounded by Remark 6.3.

## Main results

* `AreFourierMukaiPartners.refl`, `AreFourierMukaiPartners.symm`, `AreFourierMukaiPartners.trans`.
* `equivalence_areFourierMukaiPartners`: Remark 2.27 as printed.

## References

* [GL26, Remark 2.27]
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Openness

open FourierMukai.AlgebraicSpace

open FourierMukai.CategoricalPreliminaries FourierMukai.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})} {S' Y Y₁ Y₂ Y₃ : AlgebraicSpaces B S hS}

/-- `F : D(𝒪_{Y₁}) ⥤ D(𝒪_{Y₂})` induces an equivalence `D_qc(Y₁) → D_qc(Y₂)` as soon as it agrees
on `D_qc(Y₁)` with an equivalence `F' : D_qc(Y₁) ⥤ D_qc(Y₂)`. -/
theorem isEquivalenceOn_dqc_of_iso {F : D B S hS Y₁ ⥤ D B S hS Y₂}
    (F' : (AlgebraicSpace.Dqc Y₁).FullSubcategory ⥤ (AlgebraicSpace.Dqc Y₂).FullSubcategory)
    [F'.IsEquivalence]
    (e : F' ⋙ (AlgebraicSpace.Dqc Y₂).ι ≅ (AlgebraicSpace.Dqc Y₁).ι ⋙ F) :
    IsEquivalenceOn (AlgebraicSpace.Dqc Y₁) (AlgebraicSpace.Dqc Y₂) F := by
  have : (AlgebraicSpace.Dqc Y₂).IsClosedUnderIsomorphisms :=
    AlgebraicSpace.isClosedUnderIsomorphisms_dqc Y₂
  exact (Equivalence.isEquivalenceOn_iff_of_iso e le_rfl le_rfl).2
    ((Equivalence.isEquivalenceOn_iff_of_forall (fun X ↦ X.property) fun X ↦ X.property).2
      inferInstance)

namespace AreFourierMukaiPartners

/-- **Remark 2.27** (`rem:FMP_is_equivalence_relation`), reflexivity: for `f : Y ⟶ S'` proper
with `S'` Noetherian, `Y` is a Fourier–Mukai `S'`-partner of itself, with kernel `RΔ_*𝒪_Y`
(Lemma 2.25, `nonempty_transformOver_diagKernel_iso`; bounded coherent by Stacks 08GK).

Source statement: "Reflexive: by Lemma 2.25, for `RΔ_*𝒪_Y` is bounded pseudocoherent by
Stacks 08GK."  Flatness of `f` is not needed. -/
@[paper GL26 "rem:FMP_is_equivalence_relation" "reflexive"]
theorem refl (hS' : IsNoetherianSpace hZ S') {f : Y ⟶ S'} (hf : IsProperHom f) :
    AreFourierMukaiPartners f f :=
  ⟨diagKernel f, dbCoh_diagKernel hS' hf, isEquivalenceOn_dqc_of_iso (𝟭 _)
    (Functor.leftUnitor _ ≪≫ (nonempty_transformOver_diagKernel_iso f hf).some.symm)⟩

/-- `Rp₁_*(Lp₂^*(-) ⊗^L K)` preserves `D_qc` for `K ∈ D_qc(Y₁ ×_{S'} Y₂)` and `p₁` quasi-compact
and quasi-separated (Stacks 08F4, 08F5, 08FA). -/
theorem dqc_spanTransform_snd_fst {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'} (hf₂ : IsProperHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : AlgebraicSpace.Dqc _ K) (E : D B S hS Y₂)
    (hE : AlgebraicSpace.Dqc Y₂ E) :
    AlgebraicSpace.Dqc Y₁ ((spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) K).obj E) :=
  qcohDerived_derivedModulePushforward_obj B S hS _
    (isQuasiCompact_of_isProper (BaseChange.isProperHom_fst hf₂))
    (isQuasiSeparated_of_isProper (BaseChange.isProperHom_fst hf₂)) _
    (qcohDerived_smallEtaleDerivedTensor _ _ _
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ _ hE) hK)

/-- **Remark 2.27** (`rem:FMP_is_equivalence_relation`), symmetry: for `f_i : Y_i ⟶ S'` proper
with `S'` Noetherian, if `Y₁` and `Y₂` are Fourier–Mukai `S'`-partners then so are `Y₂`
and `Y₁`.  For an equivalence `Φ_K` with `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`, `K` is relatively perfect
over `Y₂` (Propositions 5.6 and 6.2), so `Φ_K ⊣ Φ_{K^r}` (Proposition 9.3) and `Φ_{K^r}` is an
equivalence; moved to `Y₂ ×_{S'} Y₁` (`spanTransformIsoTransformOverSymm`) its kernel is bounded
coherent (Remark 6.3).

Source statement: "Symmetric: If `Φ_K : D_qc(Y₁) → D_qc(Y₂)` is an equivalence, it suffices to
see it has an adjoint that is also a Fourier–Mukai functor, Lemma-Definition 7.10.  To see `Φ_K`
has a right (resp. left) adjoint, by Proposition 9.3 (resp. by Lemma 9.5) it suffices to see that
`K` is relatively perfect over `Y₂` (resp. over `Y₁`)."  The right adjoint is used.  The
statement implies the printed one: the morphisms `f_i`, flat in the source, need only be proper. -/
@[paper GL26 "rem:FMP_is_equivalence_relation" "symmetric"]
theorem symm (hS' : IsNoetherianSpace hZ S') {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (h : AreFourierMukaiPartners f₁ f₂) :
    AreFourierMukaiPartners f₂ f₁ := by
  obtain ⟨K, hK, hΦ⟩ := h
  have hY₁ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hW := BaseChange.isNoetherianSpace_of_isProperHom hZ _ hY₁
    (BaseChange.isProperHom_fst (f₁ := f₁) hf₂)
  have hW' := BaseChange.isNoetherianSpace_of_isProperHom hZ _ hY₂
    (BaseChange.isProperHom_fst (f₁ := f₂) hf₁)
  have hKm := BaseChange.dminusCoh_of_isPseudoCoherent hZ hW hK.1.2 hK.2
  have hp := BaseChange.isQcqsHom_snd hZ f₁ f₂ hY₂ hW hf₁
  obtain ⟨hadj, hKr⟩ :=
    FourierMukai.BaseChange.exists_adjunction_rightAdjointKernel hZ f₁ f₂
    hS' hf₁ hf₂ ⟨K, hK.1.2⟩ hK.2
    (Invariance.isRelPerfOverSnd_of_isEquivalenceOn_dqc hZ f₁ f₂ hS' hY₁ hY₂ hf₁ hKm hΦ)
    hp (coheratorAdj hZ _ hW.1 hW.2.1)
  set Kr := FourierMukai.BaseChange.rightAdjointKernel f₁ f₂ hp
    (coheratorAdj hZ _ hW.1 hW.2.1) ⟨K, hK.1.2⟩
  obtain ⟨hmap, hF⟩ := hΦ
  let G := (AlgebraicSpace.Dqc Y₁).lift ((AlgebraicSpace.Dqc Y₂).ι ⋙
    spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) Kr.obj)
    fun E ↦ dqc_spanTransform_snd_fst hf₂ Kr.property E.obj E.property
  have :=
    (hadj _ G ((AlgebraicSpace.Dqc Y₂).liftCompιIso _ _)
      ((AlgebraicSpace.Dqc Y₁).liftCompιIso _ _)).some
    |>.isEquivalence_right_of_isEquivalence_left
  have hΦ' := isEquivalenceOn_dqc_of_iso G ((AlgebraicSpace.Dqc Y₁).liftCompιIso _ _ ≪≫
    Functor.isoWhiskerLeft _ (spanTransformIsoTransformOverSymm f₁ f₂ Kr.obj).symm)
  refine ⟨_, Invariance.dbCoh_of_isEquivalenceOn_transformOver hZ f₂ f₁ hS' hY₂ hY₁ hf₂ ?_
    hΦ', hΦ'⟩
  exact BaseChange.dminusCoh_of_isPseudoCoherent hZ hW'
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ _ Kr.property)
    (isPseudoCoherent_smallEtaleDerivedModulePullback _ _ hKr.2)

/-- **Remark 2.27** (`rem:FMP_is_equivalence_relation`), transitivity: for `f_i : Y_i ⟶ S'`
proper with `S'` Noetherian and `f₁` flat, if `Y₁`, `Y₂` and `Y₂`, `Y₃` are Fourier–Mukai
`S'`-partners, so are `Y₁` and `Y₃`, with kernel `K₂ ⋆ K₁`: `Φ_{K₂ ⋆ K₁} ≅ Φ_{K₂} ∘ Φ_{K₁}`
(Lemma 2.26) is an equivalence, and `K₂ ⋆ K₁ ∈ D^-_coh` (`dminusCoh_convolution`) is bounded
(Remark 6.3).

Source statement: "Transitive: Suppose $D_{\operatorname{qc}}(Y_1)\xrightarrow{\Phi_{K_1}}
D_{\operatorname{qc}}(Y_2)\xrightarrow{\Phi_{K_2}}D_{\operatorname{qc}}(Y_3)$ are Fourier–Mukai
equivalences over `S`, where `K₁`, `K₂` are bounded pseudocoherent. On the one hand, the convolution
of pseudocoherent kernels is pseudocoherent by Stacks 08H4, 09J9, and 0D0R. On the other hand,
`Φ_{K₂ ⋆ K₁}` is also an equivalence (Lemma 2.26) and thus `K₂ ⋆ K₁ ∈ D^b_coh(Y₁ ×_S Y₃)` by Remark
6.3." Flatness of `f₂`, `f₃` is not needed. -/
@[paper GL26 "rem:FMP_is_equivalence_relation" "transitive"]
theorem trans (hS' : IsNoetherianSpace hZ S') {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'} {f₃ : Y₃ ⟶ S'}
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hf₃ : IsProperHom f₃)
    (h₁₂ : AreFourierMukaiPartners f₁ f₂) (h₂₃ : AreFourierMukaiPartners f₂ f₃) :
    AreFourierMukaiPartners f₁ f₃ := by
  obtain ⟨K₁, hK₁, hmap₁, hF₁⟩ := h₁₂
  obtain ⟨K₂, hK₂, hmap₂, hF₂⟩ := h₂₃
  have hY₁ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hY₃ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₃ hS' hf₃
  have hm : ∀ {X : AlgebraicSpaces B S hS} {E : D B S hS X}, IsNoetherianSpace hZ X →
      DbCoh X E → DminusCoh X E := fun hX hE ↦
    BaseChange.dminusCoh_of_isPseudoCoherent hZ hX hE.1.2 hE.2
  let F₁ := (AlgebraicSpace.Dqc Y₂).lift ((AlgebraicSpace.Dqc Y₁).ι ⋙ transformOver f₁ f₂ K₁)
    fun E ↦ hmap₁ E.obj E.property
  let F₂ := (AlgebraicSpace.Dqc Y₃).lift ((AlgebraicSpace.Dqc Y₂).ι ⋙ transformOver f₂ f₃ K₂)
    fun E ↦ hmap₂ E.obj E.property
  have hΦ := isEquivalenceOn_dqc_of_iso (F₁ ⋙ F₂) (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F₁ ((AlgebraicSpace.Dqc Y₃).liftCompιIso _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((AlgebraicSpace.Dqc Y₂).liftCompιIso _ _) _ ≪≫
      Functor.associator _ _ _ ≪≫
    (nonempty_transformOver_comp_iso_convolution hf₁ hfl₁ hf₂ hK₁.1.2 hK₂.1.2).some)
  have hY₁₂ := BaseChange.isNoetherianSpace_of_isProperHom hZ _ hY₁
    (BaseChange.isProperHom_fst (f₁ := f₁) hf₂)
  have hY₂₃ := BaseChange.isNoetherianSpace_of_isProperHom hZ _ hY₂
    (BaseChange.isProperHom_fst (f₁ := f₂) hf₃)
  exact ⟨_, Invariance.dbCoh_of_isEquivalenceOn_transformOver hZ f₁ f₃ hS' hY₁ hY₃ hf₁
    (dminusCoh_convolution hS' hf₁ hf₂ hf₃ (hm hY₁₂ hK₁) (hm hY₂₃ hK₂)) hΦ, hΦ⟩

end AreFourierMukaiPartners

/-- **Remark 2.27** (`rem:FMP_is_equivalence_relation`): over a Noetherian algebraic space `S'`,
being Fourier–Mukai `S'`-partners (`AreFourierMukaiPartners`) is an equivalence relation on the
proper flat morphisms to `S'` (`AreFourierMukaiPartners.refl`, `.symm`, `.trans`).

Source statement: "Let `S` be a Noetherian algebraic space.  Fourier–Mukai partnership is an
equivalence relation on the class of proper flat morphisms of Noetherian algebraic spaces over
`S`."  The sources of proper morphisms to the Noetherian `S'` are Noetherian (Stacks 04ZK, 03ZM),
so they are not assumed Noetherian. -/
@[paper GL26 "rem:FMP_is_equivalence_relation"]
theorem equivalence_areFourierMukaiPartners (hS' : IsNoetherianSpace hZ S') :
    Equivalence fun p q : {p : Σ Y : AlgebraicSpaces B S hS, Y ⟶ S' //
        IsProperHom p.2 ∧ IsFlatHom p.2} ↦ AreFourierMukaiPartners p.1.2 q.1.2 where
  refl p := AreFourierMukaiPartners.refl hS' p.2.1
  symm {p q} h := AreFourierMukaiPartners.symm hS' p.2.1 q.2.1 h
  trans {p q r} h₁₂ h₂₃ := AreFourierMukaiPartners.trans hS' p.2.1 p.2.2 q.2.1 r.2.1 h₁₂ h₂₃

end FourierMukai.Openness
