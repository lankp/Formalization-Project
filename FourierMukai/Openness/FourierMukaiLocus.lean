/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Points.Support
import FourierMukai.Invariance.RelativelyPerfectFree
import FourierMukai.Openness.Deformation
import FourierMukai.Openness.Locus.RelativelyPerfect
import FourierMukai.Openness.OpenLoci
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback

/-!
# GL26 Theorem 12.9 and Theorem 1.2: the Fourier–Mukai locus

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12.2
(`sec:fm_loci_dbcoh`), over algebraic spaces.

**Theorem 12.9** (`thm:fm_locus_weak_approx`).  Consider proper flat morphisms `f₁ : Y₁ ⟶ S`
and `f₂ : Y₂ ⟶ S` of Noetherian algebraic spaces.  Let `E ∈ D^b_coh(Y₁ ×_S Y₂)`.  Then
(1) `FM(E)` is an open subset of `|S|`; (2) `FM(E)` commutes with arbitrary base change: for every
morphism `t : T ⟶ S` of algebraic spaces, `|t|⁻¹(FM(E)) = FM(L(t')^*E)`.

**Theorem 1.2** (`thm:fm_locus`): (1) and (2), and the same for `fm(E)` when `E` is relatively
perfect over each `Y_i`.

## What is proved

* `isRelPerf_fibre_of_isEquivalenceOn`: at a point of `FM(E)` the fibre kernel is relatively
  perfect over both factors (Remark 2.7, `Invariance.isRelPerfOver_of_isEquivalenceOn`, on the
  fibre).
* `exists_isOpen_isRelPerf_baseChangeKernel`: there is an open `U ⊆ |S|` containing `FM(E)` such
  that, for the open subspace `j : U ⟶ S`, `E_j = L(j')^*E` is relatively perfect over each
  `Y_i ×_S U` (Proposition 12.8 and Theorem 6.16).
* `isOpen_FMLocus_and_preimage_FMLocus_eq_and_isEquivalenceOn_of_point_eq` and
  `isOpen_FMLocus_and_preimage_FMLocus_eq` (**Theorem 12.9**), from Lemma 12.2, Theorem 12.3,
  Proposition 12.8, Theorem 6.16 and Remark 2.7.
* `isOpen_FMLocus_fmLocus_and_preimage_eq` (**Theorem 1.2**), from Theorem 12.9, Theorem 12.3 and
  Corollary 12.4.

## Proof

`U = U₁ ∩ U₂`, the relatively perfect loci of Proposition 12.8
(`Openness.isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd`), is
open; `FM(E) ⊆ U` by Remark 2.7
(`Invariance.isRelPerfOver_of_isEquivalenceOn`); `E_j` is relatively perfect over each `Y_i
×_S U` by Theorem 6.16, (3) ⇒ (1), on the Noetherian algebraic space `U`, the fibre of `E_j` at `a :
Spec k ⟶ U` being the fibre of `E` at `j ∘ a` (`isRelPerfOverFst_baseChangeKernel_comp_iff`).  A
representative of a point of `U` factors through `j` (`exists_representative_openSubspace`), and the
fibre transforms of `E_j` at `a` and of `E` at `j ∘ a` agree (`mem_locus_baseChangeKernel_iff`).
Hence `FM(E) = |j|(FM(E_j))`, which is open by Theorem 12.3 on `U`, `|j|` being open.

For (2): `FM(L(t')^*E) ⊆ |t|⁻¹(FM(E))` holds for every kernel (`FMLocus_baseChangeKernel_subset`);
conversely, for `q ∈ |T|` with `t(q) ∈ FM(E) ⊆ U` and a representative `z` of `q`, `t ∘ z`
factors as `j ∘ a`, and Lemma 12.2 applied to `E_j` on `U` (`|j|` is injective) shows that the
fibre transform of `E_j` at `a`, which is that of `L(t')^*E` at `z`, is an equivalence.  The same
argument shows that whether the fibre transform of `E` at a representative of a point is an
equivalence does not depend on the representative.

The hypotheses "`Y₁`, `Y₂` Noetherian" of the statement follow from `S` Noetherian and `f_i`
proper.

## Non-vacuity

`FourierMukaiExamples/Openness/FibreTransform.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Openness

open FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries
  FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect
open FourierMukai.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A representative `x : Spec k ⟶ X` of a point of an open subset `W ⊆ |X|` factors through
the open subspace with point set `W` (Stacks 03BZ). -/
theorem exists_representative_openSubspace {X : AlgebraicSpaces B S hS} (W : Set (Pts X))
    (hW : IsOpen W) (x : Representative X) (hx : x.point ∈ W) :
    ∃ z : Representative (openSubspace W hW),
      AlgebraicSpace.ofHom (z.hom ≫ openSubspaceι W hW) = x := by
  have hr : Set.range (ptsMap x.hom) ⊆ W := by
    rintro _ ⟨a, rfl⟩
    have h := (AlgebraicSpace.range_ptsMap x.hom).subset ⟨a, rfl⟩
    rw [AlgebraicSpace.ofHom_hom x] at h
    exact Set.mem_singleton_iff.1 h ▸ hx
  have h : (AlgebraicSpace.ofHom (openSubspaceLift W hW x.hom hr)).hom ≫ openSubspaceι W hW =
    x.hom :=
    (congrArg (fun m => m ≫ openSubspaceι W hW) (AlgebraicSpace.hom_ofHom _)).trans
      (openSubspaceLift_ι W hW x.hom hr)
  exact ⟨AlgebraicSpace.ofHom (openSubspaceLift W hW x.hom hr),
    (congrArg (fun m => AlgebraicSpace.ofHom m) h).trans (AlgebraicSpace.ofHom_hom x)⟩

section Theorem

variable
  (hZ : B.Contains (⊤_ Scheme.{u}))
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

include hZ in
/-- **At a point of `FM(E)` the fibre kernel is relatively perfect over both factors** (used for
Theorem 12.9, `thm:fm_locus_weak_approx`: "by Remark 2.7 we have `E_p` is relatively
perfect over each `Y_i^p`"): for `f_i` proper, `E ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and
`x : Spec k ⟶ S'`, if the fibre transform of `E` at `x` is an equivalence on `D_qc`, then
`L(x')^*E` is relatively perfect over each `Y_i ×_{S'} Spec k`. -/
theorem isRelPerf_fibre_of_isEquivalenceOn (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hEq : Dqc _ E) (hEpc : AlgebraicSpace.IsPseudoCoherent _ E)
    (x : Representative S')
    (h : IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom E)) :
    IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (IntegralTransform.baseChangeKernel f₁ f₂ x.hom E) ∧
      IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (IntegralTransform.baseChangeKernel f₁ f₂ x.hom E) := by
  have hk := isNoetherianSpace_space hZ x
  have hA₁ := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ x.hom) hk
    (isProperHom_snd hf₁)
  have hA₂ := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₂ x.hom) hk
    (isProperHom_snd hf₂)
  have hW := isNoetherianSpace_of_isProperHom hZ
    (pullback.fst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)) hA₁
    (isProperHom_fst (isProperHom_snd hf₂))
  exact Invariance.isRelPerfOver_of_isEquivalenceOn hZ (pullback.snd f₁ x.hom)
    (pullback.snd f₂ x.hom) hk hA₁ hA₂ (isProperHom_snd hf₁) (isProperHom_snd hf₂) _
    (dminusCoh_of_isPseudoCoherent hZ hW
      (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ E hEq)
      (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ E hEpc))
    (Or.inl h)

/-- The cube map `Y₁ ×_{S'} Y₂ ×_{S'} T ⟶ Y₁ ×_{S'} Y₂` of a flat `t : T ⟶ S'` is flat. -/
theorem isFlatHom_cubeMap {T : AlgebraicSpaces B S hS} (t : T ⟶ S') (ht : IsFlatHom t) :
    IsFlatHom (cubeMap f₁ f₂ t) :=
  IntegralTransform.isFlatHom_of_isPullback (isPullback_cubeMap_fst f₁ f₂ t).flip
    (IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ t).flip ht)

/-- **The open neighbourhood of `FM(E)` on which `E` is relatively perfect** (used for
Theorem 12.9, `thm:fm_locus_weak_approx`): let `f_i : Y_i ⟶ S'` be proper flat with `S'` Noetherian
and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  There is an open `U ⊆ |S'|` with `FM(E) ⊆ U` such that, for the
open subspace `j : U ⟶ S'`, `L(j')^*E` is relatively perfect over each `Y_i ×_{S'} U`.
`U = U₁ ∩ U₂` (Proposition 12.8); Remark 2.7
(`Invariance.isRelPerfOver_of_isEquivalenceOn`); Theorem 6.16, (3) ⇒ (1). -/
theorem exists_isOpen_isRelPerf_baseChangeKernel (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E) :
    ∃ (W : Set (Pts S')) (hW : IsOpen W), FMLocus f₁ f₂ E ⊆ W ∧
      IsRelPerfOverFst (pullback.snd f₁ (openSubspaceι W hW))
          (pullback.snd f₂ (openSubspaceι W hW))
          (IntegralTransform.baseChangeKernel f₁ f₂ (openSubspaceι W hW) E) ∧
        IsRelPerfOverSnd (pullback.snd f₁ (openSubspaceι W hW))
          (pullback.snd f₂ (openSubspaceι W hW))
          (IntegralTransform.baseChangeKernel f₁ f₂ (openSubspaceι W hW) E) := by
  obtain ⟨hU₁, hU₂⟩ := isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd hZ f₁ f₂ hS' hf₁ hfl₁
    hf₂ hfl₂ hE
  have hW : IsOpen (relPerfLocusFst f₁ f₂ E ∩ relPerfLocusSnd f₁ f₂ E) := hU₁.inter hU₂
  have hj := isNoetherianSpace_openSubspace _ hW hZ hS'
  have hEj : DbCoh _ (IntegralTransform.baseChangeKernel f₁ f₂ (openSubspaceι _ hW) E) :=
    ⟨dbqc_pull_of_isFlat _
        (isFlatHom_cubeMap f₁ f₂ _ (isFlatHom_openSubspaceι _ hW)) hE.1,
      AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ _ hE.2⟩
  have hmem : ∀ x' : Representative (openSubspace _ hW),
      ptsMap (openSubspaceι _ hW) x'.point ∈
        relPerfLocusFst f₁ f₂ E ∩ relPerfLocusSnd f₁ f₂ E :=
    fun x' => (range_ptsMap_openSubspaceι _ hW).subset ⟨x'.point, rfl⟩
  refine ⟨_, hW, ?_, ?_, ?_⟩
  · rintro p ⟨x, hx, hxE⟩
    obtain ⟨h1, h2⟩ := isRelPerf_fibre_of_isEquivalenceOn hZ f₁ f₂ hf₁ hf₂ hE.1.2 hE.2 x hxE
    exact ⟨⟨x, hx, h1⟩, ⟨x, hx, h2⟩⟩
  · refine ((isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae hZ
      _ _
      hj (isProperHom_snd hf₁) (isProperHom_snd hf₂)
      (IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₂ _) hfl₂) hEj).out 3
        1).1
      fun x' => ?_
    refine (isRelPerfOverFst_baseChangeKernel_comp_iff f₁ f₂ _ x'.hom).2 ?_
    have h := (relPerfLocusFst_eq_forall
      (hZ := hZ)
      f₁ f₂ hS' hf₁ hf₂ hfl₂ hE).subset
      (hmem x').1
    exact (isRelPerfOver_baseChangeKernel_congr f₁ f₂ (AlgebraicSpace.hom_ofHom _) E).1.1
      (h (AlgebraicSpace.ofHom (x'.hom ≫ openSubspaceι _ hW)) (point_ofHom_comp x' _))
  · refine ((isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae hZ
      _ _
      hj (isProperHom_snd hf₁)
      (IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ _) hfl₁)
      (isProperHom_snd hf₂) hEj).out 3 1).1 fun x' => ?_
    refine (isRelPerfOverSnd_baseChangeKernel_comp_iff f₁ f₂ _ x'.hom).2 ?_
    have h := (relPerfLocusSnd_eq_forall
      (hZ := hZ)
      f₁ f₂ hS' hf₁ hfl₁ hf₂ hE).subset
      (hmem x').2
    exact (isRelPerfOver_baseChangeKernel_congr f₁ f₂ (AlgebraicSpace.hom_ofHom _) E).2.1
      (h (AlgebraicSpace.ofHom (x'.hom ≫ openSubspaceι _ hW)) (point_ofHom_comp x' _))

/-- **Theorem 12.9** (`thm:fm_locus_weak_approx`) with the independence of the representative,
from Lemma 12.2 (`fFOrEquivOn_fibreTransform_iff_of_point_eq`) and Theorem 12.3
(`isOpen_FMLocus_and_isOpen_fmLocus`), with Remark 2.7
(`Invariance.isRelPerfOver_of_isEquivalenceOn`): let
`f_i : Y_i ⟶ S'` be proper flat morphisms with `S'` Noetherian and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.
Then (1) `FM(E)` is open in `|S'|`; (2) `|t|⁻¹(FM(E)) = FM(L(t')^*E)` for every morphism
`t : T ⟶ S'`; and whether the fibre transform of `E` at a representative of a point is an
equivalence does not depend on the representative.  `T` is any algebraic space (module docstring).
-/
theorem isOpen_FMLocus_and_preimage_FMLocus_eq_and_isEquivalenceOn_of_point_eq (hS' :
    IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E) :
    IsOpen (FMLocus f₁ f₂ E) ∧
      (∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'),
        ptsMap t ⁻¹' FMLocus f₁ f₂ E =
          FMLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
            (IntegralTransform.baseChangeKernel f₁ f₂ t E)) ∧
      ∀ x y : Representative S', x.point = y.point →
        IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom E) →
        IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ y.hom E) := by
  obtain ⟨W, hW, hsub, hr1, hr2⟩ := exists_isOpen_isRelPerf_baseChangeKernel
    hZ f₁ f₂ hS' hf₁ hfl₁
    hf₂ hfl₂ hE
  have hj := isNoetherianSpace_openSubspace W hW hZ hS'
  have hg₁ : IsProperHom (pullback.snd f₁ (openSubspaceι W hW)) := isProperHom_snd hf₁
  have hg₂ : IsProperHom (pullback.snd f₂ (openSubspaceι W hW)) := isProperHom_snd hf₂
  have hgfl₁ : IsFlatHom (pullback.snd f₁ (openSubspaceι W hW)) :=
    IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ _) hfl₁
  have hgfl₂ : IsFlatHom (pullback.snd f₂ (openSubspaceι W hW)) :=
    IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₂ _) hfl₂
  have hEj : DbCoh _ (IntegralTransform.baseChangeKernel f₁ f₂ (openSubspaceι W hW) E) :=
    ⟨dbqc_pull_of_isFlat _
        (isFlatHom_cubeMap f₁ f₂ _ (isFlatHom_openSubspaceι W hW)) hE.1,
      AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ _ hE.2⟩
  -- the fibre of `E_j` at `z` is the fibre of `E` at `j ∘ z`
  have key : ∀ z : Representative (openSubspace W hW),
      IsEquivalenceOn (Dqc _) (Dqc _)
          (IntegralTransform.fibreTransform (pullback.snd f₁ (openSubspaceι W hW))
            (pullback.snd f₂ (openSubspaceι W hW)) z.hom
            (IntegralTransform.baseChangeKernel f₁ f₂ (openSubspaceι W hW) E)) ↔
        IsEquivalenceOn (Dqc _) (Dqc _)
          (IntegralTransform.fibreTransform f₁ f₂
            (AlgebraicSpace.ofHom (z.hom ≫ openSubspaceι W hW)).hom E) :=
    fun z => mem_locus_baseChangeKernel_iff f₁ f₂ (openSubspaceι W hW) true E z
  -- independence of the representative
  have indep : ∀ x y : Representative S', x.point = y.point →
      IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom E) →
      IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ y.hom E) := by
    intro x y hxy hx
    have hxW : x.point ∈ W := hsub ⟨x, rfl, hx⟩
    obtain ⟨zx, rfl⟩ := exists_representative_openSubspace W hW x hxW
    obtain ⟨zy, rfl⟩ := exists_representative_openSubspace W hW y (hxy ▸ hxW)
    have hz : zx.point = zy.point :=
      (isOpenEmbedding_ptsMap_openSubspaceι W hW).injective
        ((point_ofHom_comp zx _).symm.trans (hxy.trans (point_ofHom_comp zy _)))
    exact (key zy).1 ((fFOrEquivOn_fibreTransform_iff_of_point_eq hZ _ _ hj hg₁ hgfl₁ hg₂ hgfl₂ _
      hEj.1.2 hEj.2 hr1 hr2 true zx zy
      hz).1 ((key zx).2 hx))
  refine ⟨?_, fun T t => Set.Subset.antisymm ?_
    (FMLocus_baseChangeKernel_subset f₁ f₂ t E), indep⟩
  · have himg : FMLocus f₁ f₂ E = ptsMap (openSubspaceι W hW) ''
        FMLocus (pullback.snd f₁ (openSubspaceι W hW)) (pullback.snd f₂ (openSubspaceι W hW))
          (IntegralTransform.baseChangeKernel f₁ f₂ (openSubspaceι W hW) E) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro p ⟨x, hx, hxE⟩
        obtain ⟨z, rfl⟩ := exists_representative_openSubspace W hW x (hsub ⟨x, rfl, hxE⟩)
        exact ⟨z.point, ⟨z, rfl, (key z).2 hxE⟩, (point_ofHom_comp z _).symm.trans hx⟩
      · rintro _ ⟨q, hq, rfl⟩
        exact FMLocus_baseChangeKernel_subset f₁ f₂ (openSubspaceι W hW) E hq
    rw [himg]
    exact (isOpenEmbedding_ptsMap_openSubspaceι W hW).isOpenMap _
      (isOpen_FMLocus_and_isOpen_fmLocus hZ _ _ hj hg₁ hgfl₁ hg₂ hgfl₂ _ hEj.1.2 hEj.2 hr1 hr2).1
  · rintro q ⟨x, hx, hxE⟩
    obtain ⟨z, hz⟩ := Representative.exists_represents q
    refine ⟨z, hz, (mem_locus_baseChangeKernel_iff f₁ f₂ t true E z).2
      (indep x _ ?_ hxE)⟩
    exact hx.trans ((congrArg (ptsMap t) hz).symm.trans (point_ofHom_comp z t).symm)

end Theorem

/-! ### Theorems 12.9 and 1.2 -/

/-- **Theorem 12.9** (`thm:fm_locus_weak_approx`).  Consider proper flat morphisms
`f₁ : Y₁ ⟶ S'` and `f₂ : Y₂ ⟶ S'` with `S'` Noetherian, and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  Then
(1) `FM(E)` is an open subset of `|S'|`; (2) `FM(E)` commutes with arbitrary base change: for every
morphism `t : T ⟶ S'` of algebraic spaces, `|t|⁻¹(FM(E)) = FM(L(t')^*E)`.  `Y₁`, `Y₂` are
Noetherian, being proper over `S'`.

Source statement: "Consider proper flat morphisms $f_1\colon Y_1 \to S$ and
$f_2\colon Y_2 \to S$ of Noetherian algebraic spaces.  Let $E\in D_{coh}^b(Y_1 \times_{S} Y_2)$.
Then: (1) $\operatorname{FM}(E)$ is an open subset of $|S|$; (2) $\operatorname{FM}(E)$ commutes
with arbitrary base change: for every morphism $t\colon T \to S$ of algebraic spaces, with
induced map $t^\prime$ on the product,
$t^{-1}(\operatorname{FM}(E))=\operatorname{FM}(\mathbf{L}(t^\prime)^\ast E)$." -/
@[paper GL26 "thm:fm_locus_weak_approx"]
theorem isOpen_FMLocus_and_preimage_FMLocus_eq (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : DbCoh _ E) :
    IsOpen (FMLocus f₁ f₂ E) ∧
      ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'),
        ptsMap t ⁻¹' FMLocus f₁ f₂ E =
          FMLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
            (IntegralTransform.baseChangeKernel f₁ f₂ t E) :=
  have h := isOpen_FMLocus_and_preimage_FMLocus_eq_and_isEquivalenceOn_of_point_eq hZ f₁ f₂ hS'
    hf₁ hfl₁ hf₂ hfl₂ hE
  ⟨h.1, h.2.1⟩

/-- **Theorem 1.2** (`thm:fm_locus`; the main theorem).  Let `f_i : Y_i ⟶ S'` be proper flat
morphisms with `S'` Noetherian and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  Then (1) `FM(K)` is open in `|S'|`
and (2) commutes with arbitrary base change; if moreover `K` is relatively perfect over both
`Y_i`, then `fm(K)` is an open subset of `|S'|` and commutes with arbitrary base change.  From
Theorem 12.9 (`isOpen_FMLocus_and_preimage_FMLocus_eq`), Theorem 12.3
(`isOpen_FMLocus_and_isOpen_fmLocus`) and Corollary 12.4
(`preimage_fmLocus_eq_and_preimage_FMLocus_eq`).  `Y₁`, `Y₂` are Noetherian, being proper over
`S'`.

Source statement: "Consider proper flat morphisms $f_1\colon Y_1 \to S$ and
$f_2\colon Y_2 \to S$ of Noetherian algebraic spaces.  Let $K\in D_{coh}^b(Y_1 \times_{S} Y_2)$.
Then: (1) $\operatorname{FM}(K)$ is an open subset of $|S|$; (2) $\operatorname{FM}(K)$ commutes
with arbitrary base change.  If $K$ is relatively perfect over both $Y_i$, then a similar
statement holds for $\operatorname{fm}(K)$." -/
@[paper GL26 "thm:fm_locus"]
theorem isOpen_FMLocus_fmLocus_and_preimage_eq (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) (K : D B S hS (pullback f₁ f₂))
    (hK : DbCoh _ K) :
    (IsOpen (FMLocus f₁ f₂ K) ∧
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'),
          ptsMap t ⁻¹' FMLocus f₁ f₂ K =
            FMLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
              (IntegralTransform.baseChangeKernel f₁ f₂ t K)) ∧
      (IsRelPerfOverFst f₁ f₂ K → IsRelPerfOverSnd f₁ f₂ K →
        IsOpen (fmLocus f₁ f₂ K) ∧
          ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'),
            ptsMap t ⁻¹' fmLocus f₁ f₂ K =
              fmLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
                (IntegralTransform.baseChangeKernel f₁ f₂ t K)) :=
  ⟨isOpen_FMLocus_and_preimage_FMLocus_eq hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK, fun h1 h2 =>
    ⟨(isOpen_FMLocus_and_isOpen_fmLocus hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hK.1.2 hK.2 h1 h2).2,
      fun _ t => (preimage_fmLocus_eq_and_preimage_FMLocus_eq hZ f₁ f₂ t hS' hf₁ hfl₁ hf₂ hfl₂ K
        hK.1.2 hK.2 h1 h2).1⟩⟩

end FourierMukai.Openness
