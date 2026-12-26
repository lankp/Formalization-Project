/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Points.CommonRepresentative
public import FourierMukai.BaseChange.Adjoints.AdjointKernel
public import FourierMukai.BaseChange.BoundedCoherent.BaseChangePseudoCoherent
public import FourierMukai.BaseChange.BoundedCoherent.PreservationCriterion
public import FourierMukai.BaseChange.BoundedCoherent.Reflecting
public import FourierMukai.Equivalence.DescentFaithfullyFlat
public import FourierMukai.Invariance.Compact
public import FourierMukai.Openness.CubeComposition
public import FourierMukai.RelativelyQuasiPerfect.DualQuasiPerfect
public import FourierMukai.Statements.Notions
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback

/-!
# GL26 Lemma 12.2: full faithfulness at a point does not depend on the representative

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12.1
(`sec:loci_rel_perf`), over algebraic spaces.

**Lemma 12.2** (`lem:independence_for_rep_with_ff_or_eq`): in Setup 2.20
(`setup:fm_cube_pullback`), let `K ∈ D_qc(Y₁ ×_S Y₂)` be pseudocoherent and relatively perfect
over each `Y_i`.  The condition that `Φ_K` is fully faithful (resp. an equivalence) at some
`p ∈ |S|` is independent of the representative of `p`.

## Main results

* `fFOrEquivOn_fibreTransform_iff_of_point_eq`: **Lemma 12.2**.
* `fullyFaithfulOn_fibreTransform_of_point_eq`: the implication for two representatives and full
  faithfulness, with the relative perfectness asked only of the kernel at the second one.
* `isRelPerfOverSnd_baseChangeKernel_of_point_eq`: whether `L(t')^*K` is relatively perfect over
  `Y₂ ×_S Spec k` does not depend on the representative `t`.
* `isRelPerfOverSnd_symm_rightAdjointKernel`: if `Φ_{L(t')^*K}` is an equivalence, then
  `L(t')^*K^r` is relatively perfect over `Y₁ ×_S T`.
* `isEquivalenceOn_fibreTransform_of_point_eq`: the implication for two representatives and
  equivalences.

## Implementation notes

### Proof

Let `t : Spec k ⟶ S`, `h : Spec k' ⟶ S` represent `p`, and let `b : Spec ℓ ⟶ Spec k`,
`a : Spec ℓ ⟶ Spec k'` with `t ∘ b = h ∘ a`.

*Full faithfulness.*  It ascends along `b` (Proposition 10.12 on `D_qc`,
`Equivalence.ascent_dqc`) and descends along the faithfully flat `a` (Proposition 10.11 (1),
`Equivalence.descent_dbCoh_quasiAffine_faithfullyFlat`); Lemma 10.9 passes between
`D_qc` and `D^b_coh`.

*Equivalences.*  By Proposition 9.3, `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K^r}` with `K^r ∈ D^b_coh`.  If
`Φ_{L(t')^*K}` is an equivalence, so is `Φ_{L(t')^*K^r}`; it restricts to the compact objects, that
is, to `Perf`, so `L(t')^*K^r` is relatively perfect over `Y₁ ×_S Spec k` (Corollary 1.4).  By
Lemma 6.14 and Proposition 6.15 (1), `L(h')^*K^r` is relatively perfect over `Y₁ ×_S Spec k'`.
The case of full faithfulness applies to `K` and to `K^r`: the adjoint functors `Φ_{L(h')^*K}` and
`Φ_{L(h')^*K^r}` are both fully faithful, hence inverse equivalences.

`Φ_{K^r}` goes from `Y₂` to `Y₁`.  It is written as the transform over `S` from `Y₂` to `Y₁` with
kernel `σ^*K^r`, for the symmetry `σ : Y₂ ×_S Y₁ ≅ Y₁ ×_S Y₂` (`fibreTransformSymmIso`), so that
the results on transforms apply to it with `f₁` and `f₂` exchanged.

The hypotheses are satisfiable: `FourierMukaiExamples/Openness/FibreTransform.lean`.

## References

* [GL26, Lemma 12.2]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Openness

open FourierMukai.AlgebraicSpace FourierMukai.BaseChange FourierMukai.CategoricalPreliminaries
  FourierMukai.Equivalence FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Lemma 12.2 -/

section Lemma

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Relative perfectness of the fibres of a kernel does not depend on the representative**: for
representatives `x`, `y` of one point of `|S'|`, if `L(x')^*K` is relatively perfect over
`Y₂ ×_{S'} Spec k`, then `L(y')^*K` is relatively perfect over `Y₂ ×_{S'} Spec k'`.  Lemma 6.14
along a common extension `Spec ℓ ⟶ Spec k` and Proposition 6.15 (1) along `Spec ℓ ⟶ Spec k'`. -/
theorem isRelPerfOverSnd_baseChangeKernel_of_point_eq (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K)
    (x y : Representative S') (hxy : x.point = y.point)
    (h : IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
      (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)) :
    IsRelPerfOverSnd (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom)
      (IntegralTransform.baseChangeKernel f₁ f₂ y.hom K) := by
  obtain ⟨r, b, a, hb, ha⟩ := exists_common_representative x y hxy
  have h₁ := isRelPerfOverSnd_baseChangeKernel (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
    (fieldMap b) (isNoetherianSpace_space x) (isNoetherianSpace_space r) (isProperHom_snd hf₁)
    (IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ x.hom) hfl₁)
      (isProperHom_snd hf₂)
    (isQuasiAffineHom_fieldMap b) h
  have h₂ := (isRelPerfOver_baseChangeKernel_congr f₁ f₂ hb K).2.1
    ((isRelPerfOverSnd_baseChangeKernel_comp_iff f₁ f₂ x.hom (fieldMap b)).1 h₁)
  exact isRelPerfOverSnd_of_faithfullyFlat_baseChangeKernel (pullback.snd f₁ y.hom)
    (pullback.snd f₂ y.hom) (fieldMap a) (isFlatHom_fieldMap a) (isSurjective_fieldMap a)
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ K hKq)
    ((isRelPerfOverSnd_baseChangeKernel_comp_iff f₁ f₂ y.hom (fieldMap a)).2
      ((isRelPerfOver_baseChangeKernel_congr f₁ f₂ ha K).2.2 h₂))

/-- **Full faithfulness on `D_qc` descends along a faithfully flat quasi-affine morphism**: let
`f_i : Y_i ⟶ S'` be proper flat, `S'` and `T` Noetherian, `t : T ⟶ S'` quasi-affine, flat and
surjective, and `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i`.  If
`Φ_{L(t')^*K}` is fully faithful on `D_qc`, so is `Φ_K`: Lemma 10.9 over `T`, Proposition 10.11 (1)
and Lemma 10.9 over `S'`. -/
theorem fullyFaithfulOn_dqc_of_faithfullyFlat {T : AlgebraicSpaces B S hS} (t : T ⟶ S')
    (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : AlgebraicSpace.IsQuasiAffineHom t) (htfl : IsFlatHom t) (hts : IsSurjective B S hS t.hom)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K)
    (h : FullyFaithfulOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t K)) :
    FullyFaithfulOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K) := by
  -- Lemma 10.9 over `T`: from `D_qc` to `D^b_coh`
  have h₁ := ((tfae_fFOrEquivOn_dqc_dbCoh_perf_core (pullback.snd f₁ t) (pullback.snd f₂ t) hT
    (isNoetherianSpace_of_isProperHom _ hT (isProperHom_snd hf₁))
    (isNoetherianSpace_of_isProperHom _ hT (isProperHom_snd hf₂))
    (isProperHom_snd hf₁) (isProperHom_snd hf₂)
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (cubeMap f₁ f₂ t) _ hKq)
    (isPseudoCoherent_smallEtaleDerivedModulePullback (cubeMap f₁ f₂ t) _ hKpc)
    (isRelPerfOverFst_baseChangeKernel f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ ht h1)
    (isRelPerfOverSnd_baseChangeKernel f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ ht h2)).1.out 1 2).1 h
  -- Proposition 10.11 (1) along `t`
  have h₂ := descent_dbCoh_quasiAffine_faithfullyFlat f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ ht htfl
    hts _ hKq hKpc h1 h2 false h₁
  -- Lemma 10.9 over `S'`: from `D^b_coh` to `D_qc`
  exact ((tfae_fFOrEquivOn_dqc_dbCoh_perf_core f₁ f₂ hS'
    (isNoetherianSpace_of_isProperHom _ hS' hf₁) (isNoetherianSpace_of_isProperHom _ hS' hf₂)
    hf₁ hf₂ hKq hKpc h1 h2).1.out 1 2).2 h₂

/-- **Lemma 12.2, full faithfulness, one implication** (`lem:independence_for_rep_with_ff_or_eq`):
in Setup 2.20 let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent, and let `x`, `y` be representatives
of one point of `|S'|` such that `L(y')^*K` is relatively perfect over each `Y_i ×_{S'} Spec k'`.
If the fibre transform at `x` is fully faithful on `D_qc`, so is the fibre transform at `y`. -/
theorem fullyFaithfulOn_fibreTransform_of_point_eq
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (x y : Representative S') (hxy : x.point = y.point)
    (h1 : IsRelPerfOverFst (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom)
      (IntegralTransform.baseChangeKernel f₁ f₂ y.hom K))
    (h2 : IsRelPerfOverSnd (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom)
      (IntegralTransform.baseChangeKernel f₁ f₂ y.hom K))
    (h : FullyFaithfulOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)) :
    FullyFaithfulOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ y.hom K) := by
  obtain ⟨r, b, a, hb, ha⟩ := exists_common_representative x y hxy
  have hx := isNoetherianSpace_space x
  have hy := isNoetherianSpace_space y
  have hr := isNoetherianSpace_space r
  have hfl (z : Representative S') {Y : AlgebraicSpaces B S hS} {f : Y ⟶ S'} (hf : IsFlatHom f) :
      IsFlatHom (pullback.snd f z.hom) :=
    IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f z.hom) hf
  -- Proposition 10.12 along `b : Spec ℓ ⟶ Spec k`
  have h₁ := (ascent_dqc (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom) (fieldMap b) hx hr
    (isProperHom_snd hf₁) (hfl x hfl₁) (isProperHom_snd hf₂) (hfl x hfl₂)
    (isQuasiAffineHom_fieldMap b)
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (cubeMap f₁ f₂ x.hom) K hKq)).1 h
  -- `t ∘ b = h ∘ a`
  have h₂ : FFOrEquivOn false (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ r.hom K) :=
    (fFOrEquivOn_fibreTransform_congr f₁ f₂ hb false (fun X ↦ Dqc X) K).1
      ((fFOrEquivOn_dqc_fibreTransform_comp_iff f₁ f₂ x.hom (fieldMap b) false K).1 h₁)
  have h₃ := (fFOrEquivOn_dqc_fibreTransform_comp_iff f₁ f₂ y.hom (fieldMap a) false K).2
    ((fFOrEquivOn_fibreTransform_congr f₁ f₂ ha false (fun X ↦ Dqc X) K).2 h₂)
  -- Lemma 10.9 and Proposition 10.11 (1) along `a : Spec ℓ ⟶ Spec k'`
  exact fullyFaithfulOn_dqc_of_faithfullyFlat (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom)
    (fieldMap a) hy hr (isProperHom_snd hf₁) (hfl y hfl₁) (isProperHom_snd hf₂) (hfl y hfl₂)
    (isQuasiAffineHom_fieldMap a) (isFlatHom_fieldMap a) (isSurjective_fieldMap a)
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (cubeMap f₁ f₂ y.hom) K hKq)
    (isPseudoCoherent_smallEtaleDerivedModulePullback (cubeMap f₁ f₂ y.hom) K hKpc) h1 h2 h₃

/-! ### The right adjoint kernel -/

section RightAdjoint

/-- The fibre transform preserves `D_qc` (Stacks 08F4, 08F5, 08FA). -/
theorem dqc_fibreTransform_obj {T : AlgebraicSpaces B S hS} (t : T ⟶ S') (hf₁ : IsProperHom f₁)
    {K : D B S hS (pullback f₁ f₂)} (hK : Dqc _ K) (E : D B S hS (pullback f₁ t))
    (hE : Dqc _ E) : Dqc _ ((IntegralTransform.fibreTransform f₁ f₂ t K).obj E) :=
  ((BaseChange.transform (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
    (IntegralTransform.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
    (IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
    ((pullQc (cubeMap f₁ f₂ t)).obj ⟨K, hK⟩)).obj ⟨E, hE⟩).property

/-- A functor that induces an equivalence `D_qc(Y₁) → D_qc(Y₂)`, for `Y_i` Noetherian, maps perfect
complexes to perfect complexes: they are the compact objects of `D_qc` (Stacks 09M8). -/
theorem perf_obj_of_isEquivalenceOn_dqc (hY₁ : IsNoetherianSpace Y₁)
    (hY₂ : IsNoetherianSpace Y₂) {F : D B S hS Y₁ ⥤ D B S hS Y₂}
    (h : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) F) {A : D B S hS Y₁} (hA : Perf Y₁ A) :
    Perf Y₂ (F.obj A) := by
  obtain ⟨hF, _⟩ := h
  exact (Invariance.isEquivalenceOn_perf_of_isEquivalence
    ((Dqc Y₂).lift ((Dqc Y₁).ι ⋙ F) fun X ↦ hF X.obj X.property)
    hY₁.1 hY₁.2.1 hY₂.1 hY₂.2.1).choose ⟨A, Perfectness.perf_le_dqc A hA⟩ hA

variable {T : AlgebraicSpaces B S hS} (t : T ⟶ S') (hS' : IsNoetherianSpace S')
  (hT : IsNoetherianSpace T) (ht : AlgebraicSpace.IsQuasiAffineHom t) (hf₁ : IsProperHom f₁)
  (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (K : (Dqc (pullback f₁ f₂)).FullSubcategory)
  (hKpc : AlgebraicSpace.IsPseudoCoherent _ K.obj) (hK₂ : IsRelPerfOverSnd f₁ f₂ K.obj)
  (hp : Duality.IsQcqsHom (pullback.snd f₁ f₂))
  {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)

include hS' hT ht hf₁ hfl₁ hf₂ hKpc hK₂ in
/-- **`Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K^r}` on `D_qc`** for `t` quasi-affine (Proposition 9.3 (2),
`BaseChange.rightAdjointKernel_baseChange`), with `Φ_{L(t')^*K^r}` written as the fibre
transform from `Y₂` to `Y₁` with kernel `σ^*K^r`, `σ : Y₂ ×_{S'} Y₁ ≅ Y₁ ×_{S'} Y₂` the symmetry. -/
theorem nonempty_fibreTransform_adjunction_symm
    (F : (Dqc (pullback f₁ t)).FullSubcategory ⥤ (Dqc (pullback f₂ t)).FullSubcategory)
    (G : (Dqc (pullback f₂ t)).FullSubcategory ⥤ (Dqc (pullback f₁ t)).FullSubcategory)
    (eF : F ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ IntegralTransform.fibreTransform f₁ f₂ t K.obj)
    (eG : G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ IntegralTransform.fibreTransform f₂ f₁ t
      ((pull (pullbackSymmetry f₂ f₁).hom).obj
        (BaseChange.rightAdjointKernel f₁ f₂ hp adjZ K).obj)) :
    Nonempty (F ⊣ G) := by
  have hU₂ := isNoetherianSpace_of_isProperHom (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hU₂
    (isProperHom_snd (isProperHom_snd hf₁))
  obtain ⟨⟨e⟩, -, hadj⟩ := BaseChange.rightAdjointKernel_baseChange f₁ f₂ t hS' hT ht
    hf₁ hfl₁ hf₂ K hKpc hK₂ hp adjZ
    (BaseChange.isQcqsHom_snd _ _ hU₂ hWT (isProperHom_snd hf₁))
    (coheratorAdj _ hWT.1 hWT.2.1)
  exact hadj F G eF (eG ≪≫ Functor.isoWhiskerLeft _ (fibreTransformSymmIso f₁ f₂ t _ ≪≫
    Functor.isoWhiskerLeft (pull _) (Functor.isoWhiskerRight
      ((tensor _).flip.mapIso ((Dqc _).ι.mapIso e)) (push _))))

include hS' hT ht hf₁ hfl₁ hf₂ hKpc hK₂ in
/-- If `t` is quasi-affine and `Φ_{L(t')^*K}` is an equivalence on `D_qc`, so is its right adjoint
`Φ_{L(t')^*K^r}`. -/
theorem isEquivalenceOn_fibreTransform_symm
    (h : IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t K.obj)) :
    IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₂ f₁ t
      ((pull (pullbackSymmetry f₂ f₁).hom).obj
        (BaseChange.rightAdjointKernel f₁ f₂ hp adjZ K).obj)) := by
  obtain ⟨hF, _⟩ := h
  have hG := dqc_fibreTransform_obj f₂ f₁ t hf₂
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (pullbackSymmetry f₂ f₁).hom _
      (BaseChange.rightAdjointKernel f₁ f₂ hp adjZ K).property)
  obtain ⟨adj⟩ := nonempty_fibreTransform_adjunction_symm f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ K hKpc
    hK₂ hp adjZ
    ((Dqc _).lift ((Dqc _).ι ⋙ IntegralTransform.fibreTransform f₁ f₂ t K.obj) fun X ↦
      hF X.obj X.property)
    ((Dqc _).lift ((Dqc _).ι ⋙ IntegralTransform.fibreTransform f₂ f₁ t _) fun X ↦
      hG X.obj X.property)
    ((Dqc _).liftCompιIso _ _) ((Dqc _).liftCompιIso _ _)
  exact ⟨hG, adj.isEquivalence_right_of_isEquivalence_left⟩

include hS' hT ht hf₁ hfl₁ hf₂ hKpc hK₂ in
/-- **`L(t')^*K^r` is relatively perfect over `Y₁ ×_{S'} T`** if `t` is quasi-affine and
`Φ_{L(t')^*K}` is an equivalence on `D_qc`: its right adjoint `Φ_{L(t')^*K^r}` is an equivalence,
so it preserves `Perf`, and Corollary 1.4
(`BaseChange.isRelativelyPerfect_snd_iff_transformOver_preserves_perf`) applies. -/
theorem isRelPerfOverSnd_symm_rightAdjointKernel
    (h : IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t K.obj)) :
    IsRelPerfOverSnd (pullback.snd f₂ t) (pullback.snd f₁ t)
      (IntegralTransform.baseChangeKernel f₂ f₁ t
      ((pull (pullbackSymmetry f₂ f₁).hom).obj
        (BaseChange.rightAdjointKernel f₁ f₂ hp adjZ K).obj)) := by
  have hU₁ := isNoetherianSpace_of_isProperHom (pullback.snd f₁ t) hT (isProperHom_snd hf₁)
  have hU₂ := isNoetherianSpace_of_isProperHom (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom
    (pullback.snd (pullback.snd f₂ t) (pullback.snd f₁ t)) hU₁
    (isProperHom_snd (isProperHom_snd hf₂))
  have hKr := (BaseChange.exists_adjunction_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ K hKpc
    hK₂ hp adjZ).2
  have hΨ := isEquivalenceOn_fibreTransform_symm f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ K hKpc hK₂ hp
    adjZ h
  refine (isRelativelyPerfect_snd_iff_transformOver_preserves_perf (pullback.snd f₂ t)
    (pullback.snd f₁ t) hT (isProperHom_snd hf₂) (isProperHom_snd hf₁) ?_).2
    fun A hA ↦ perf_obj_of_isEquivalenceOn_dqc hU₂ hU₁ hΨ hA
  exact BaseChange.dminusCoh_of_isPseudoCoherent hWT
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ _
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ _ hKr.1.2))
    (isPseudoCoherent_smallEtaleDerivedModulePullback _ _
      (isPseudoCoherent_smallEtaleDerivedModulePullback _ _ hKr.2))

include hS' hf₁ hf₂ hKpc hK₂ in
/-- `K^r = 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` is relatively perfect over `Y₂` (Lemma 5.10 and Proposition 6.2);
here for its pullback to `Y₂ ×_{S'} Y₁` along the symmetry. -/
theorem isRelPerfOverFst_symm_rightAdjointKernel :
    IsRelPerfOverFst f₂ f₁ ((pull (pullbackSymmetry f₂ f₁).hom).obj
      (BaseChange.rightAdjointKernel f₁ f₂ hp adjZ K).obj) := by
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hKr := (BaseChange.exists_adjunction_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ K hKpc
    hK₂ hp adjZ).2
  have h62 {E : D B S hS (pullback f₁ f₂)} (hE : Dqc _ E)
    (hEpc : AlgebraicSpace.IsPseudoCoherent _ E) :=
    (BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh (pullback.snd f₁ f₂) hY₂ hW
      (isProperHom_snd hf₁) E (BaseChange.dminusCoh_of_isPseudoCoherent hW hE hEpc)).1
  refine isRelativelyPerfect_pull_of_isoSquare (pullback.snd f₁ f₂) (pullback.fst f₂ f₁)
    (pullbackSymmetry f₂ f₁) (Iso.refl Y₂) (by simp) ((h62 hKr.1.2 hKr.2).2 ?_)
  exact RelativelyQuasiPerfect.isQuasiPerfect_qcHom_upperTimes (pullback.snd f₁ f₂) hp hY₂.1 adjZ
    ((h62 K.property hKpc).1 hK₂) hKpc (IntegralTransform.structureQcObj Y₂)
    (RelativelyQuasiPerfect.perf_structureObj Y₂)

end RightAdjoint

/-! ### Equivalences -/

/-- **The right adjoint kernel at a second representative**
(`lem:independence_for_rep_with_ff_or_eq`): under the hypotheses of Lemma 12.2, if the
fibre transform of `K` at `x` is an equivalence on `D_qc` and `y` represents the same point, then
the fibre transform at `y` of the kernel `K^r = 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` of the right adjoint, from
`Y₂` to `Y₁`, is fully faithful on `D_qc`. -/
theorem fullyFaithfulOn_fibreTransform_symm_of_point_eq (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K.obj)
    (h2 : IsRelPerfOverSnd f₁ f₂ K.obj) (hp : Duality.IsQcqsHom (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) (x y : Representative S') (hxy : x.point = y.point)
    (h : IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K.obj)) :
    FullyFaithfulOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₂ f₁ y.hom
      ((pull (pullbackSymmetry f₂ f₁).hom).obj
        (BaseChange.rightAdjointKernel f₁ f₂ hp adjZ K).obj)) := by
  have hx := isNoetherianSpace_space x
  have hqa (z : Representative S') := AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1 z
  have hKr := (BaseChange.exists_adjunction_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ K hKpc h2 hp
    adjZ).2
  have hMq := derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS
    (pullbackSymmetry f₂ f₁).hom _ (BaseChange.rightAdjointKernel f₁ f₂ hp adjZ K).property
  -- at `x`: `Φ_{L(x')^*K^r}` is an equivalence and `L(x')^*K^r` is relatively perfect over `Y₁`
  have hΨ := isEquivalenceOn_fibreTransform_symm f₁ f₂ x.hom hS' hx (hqa x) hf₁ hfl₁ hf₂ K hKpc
    h2 hp adjZ h
  have hMx := isRelPerfOverSnd_symm_rightAdjointKernel f₁ f₂ x.hom hS' hx (hqa x) hf₁ hfl₁ hf₂ K
    hKpc h2 hp adjZ h
  exact fullyFaithfulOn_fibreTransform_of_point_eq f₂ f₁ hf₂ hfl₂ hf₁ hfl₁ hMq
    (isPseudoCoherent_smallEtaleDerivedModulePullback _ _ hKr.2) x y hxy
    (isRelPerfOverFst_baseChangeKernel f₂ f₁ y.hom hS' (isNoetherianSpace_space y) hf₂ hf₁
      hfl₁ (hqa y)
      (isRelPerfOverFst_symm_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ K hKpc h2 hp adjZ))
    (isRelPerfOverSnd_baseChangeKernel_of_point_eq f₂ f₁ hf₂ hfl₂ hf₁ hMq x y hxy hMx)
    hΨ.fullyFaithfulOn

/-- **Lemma 12.2, equivalences, one implication** (`lem:independence_for_rep_with_ff_or_eq`): in
Setup 2.20 let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over each `Y_i`,
and let `x`, `y` be representatives of one point of `|S'|`.  If the fibre transform at `x` is an
equivalence on `D_qc`, so is the fibre transform at `y`: it and its right adjoint are fully
faithful. -/
theorem isEquivalenceOn_fibreTransform_of_point_eq (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K)
    (x y : Representative S') (hxy : x.point = y.point)
    (h : IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)) :
    IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ y.hom K) := by
  have hy := isNoetherianSpace_space y
  have hqa := AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1 y
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hp := BaseChange.isQcqsHom_snd f₁ f₂ hY₂ hW hf₁
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  -- at `y`: full faithfulness of `Φ_{L(y')^*K}` and of `Φ_{L(y')^*K^r}`, `K^r` the kernel of the
  -- right adjoint
  obtain ⟨hF, _, _⟩ := fullyFaithfulOn_fibreTransform_of_point_eq f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hKq
    hKpc x y hxy
    (isRelPerfOverFst_baseChangeKernel f₁ f₂ y.hom hS' hy hf₁ hf₂ hfl₂ hqa h1)
    (isRelPerfOverSnd_baseChangeKernel f₁ f₂ y.hom hS' hy hf₁ hfl₁ hf₂ hqa h2)
    h.fullyFaithfulOn
  obtain ⟨hG, _, _⟩ := fullyFaithfulOn_fibreTransform_symm_of_point_eq f₁ f₂ hS' hf₁ hfl₁ hf₂
    hfl₂ Kq hKpc h2 hp adjZ x y hxy h
  -- they are adjoint, so the unit and the counit are isomorphisms
  obtain ⟨adj⟩ := nonempty_fibreTransform_adjunction_symm f₁ f₂ y.hom hS' hy hqa hf₁ hfl₁ hf₂
    Kq hKpc h2 hp adjZ
    ((Dqc _).lift ((Dqc _).ι ⋙ IntegralTransform.fibreTransform f₁ f₂ y.hom K) fun X ↦
      hF X.obj X.property)
    ((Dqc _).lift ((Dqc _).ι ⋙ IntegralTransform.fibreTransform f₂ f₁ y.hom _) fun X ↦
      hG X.obj X.property)
    ((Dqc _).liftCompιIso _ _) ((Dqc _).liftCompιIso _ _)
  exact ⟨hF, adj.toEquivalence.isEquivalence_functor⟩

/-- **Lemma 12.2, one implication** (`lem:independence_for_rep_with_ff_or_eq`): in Setup 2.20
let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over each `Y_i`, and let
`x`, `y` be representatives of one point of `|S'|`.  If the fibre transform at `x` is fully
faithful (resp. an equivalence) on `D_qc`, so is the fibre transform at `y`. -/
theorem fFOrEquivOn_fibreTransform_of_point_eq (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool)
    (x y : Representative S') (hxy : x.point = y.point)
    (h : FFOrEquivOn equiv (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)) :
    FFOrEquivOn equiv (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ y.hom K) := by
  have hy := isNoetherianSpace_space y
  have hqa := AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1 y
  cases equiv
  · exact fullyFaithfulOn_fibreTransform_of_point_eq f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hKq hKpc x y hxy
      (isRelPerfOverFst_baseChangeKernel f₁ f₂ y.hom hS' hy hf₁ hf₂ hfl₂ hqa h1)
      (isRelPerfOverSnd_baseChangeKernel f₁ f₂ y.hom hS' hy hf₁ hfl₁ hf₂ hqa h2) h
  · exact isEquivalenceOn_fibreTransform_of_point_eq f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2
      x y hxy h

end Lemma

section Independence

/-- **Lemma 12.2** (`lem:independence_for_rep_with_ff_or_eq`).  In Setup 2.20, let
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudocoherent and relatively perfect over each `Y_i`.  Whether `Φ_K`
is fully faithful (resp. an equivalence) at `p ∈ |S'|` does not depend on the representative: for
two representatives `x`, `y` of the same point, `Φ_{L(t_x')^*K}` is fully faithful (resp. an
equivalence) on `D_qc` iff `Φ_{L(t_y')^*K}` is (`fFOrEquivOn_fibreTransform_of_point_eq`).

Source statement: "Consider \Cref{setup:fm_cube_pullback}.  Let
$K\in D_{qc}(Y_1 \times_{S} Y_2)$ be pseudocoherent and relatively perfect over each $Y_i$.  The
condition that $\Phi_K$ is fully faithful (resp. an equivalence) at some $p\in |S|$ is independent
of the representative of $p$." -/
@[paper GL26 "lem:independence_for_rep_with_ff_or_eq"]
theorem fFOrEquivOn_fibreTransform_iff_of_point_eq
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (pullback f₁ f₂)) (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K)
    (equiv : Bool) (x y : Representative S') (hxy : x.point = y.point) :
    FFOrEquivOn equiv (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K) ↔
      FFOrEquivOn equiv (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ y.hom K) :=
  ⟨fFOrEquivOn_fibreTransform_of_point_eq f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 equiv x y
      hxy,
    fFOrEquivOn_fibreTransform_of_point_eq f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 equiv y x
      hxy.symm⟩

end Independence

end FourierMukai.Openness
