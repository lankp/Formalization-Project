/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Coherent.Permanence
public import FourierMukai.AlgebraicSpace.Points.Support
public import FourierMukai.Invariance.RelativelyPerfectFree
public import FourierMukai.Openness.Deformation
public import FourierMukai.Openness.Locus.RelativelyPerfect
public import FourierMukai.Openness.OpenLoci
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback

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

## Main results

* `isRelPerf_fibre_of_isEquivalenceOn`: at a point of `FM(E)` the fibre kernel is relatively
  perfect over both factors (Remark 2.7, `Invariance.isRelPerfOver_of_isEquivalenceOn`, on the
  fibre).
* `isRelPerfOverFst_baseChangeKernel_openPointsSubspaceHom`,
  `isRelPerfOverSnd_baseChangeKernel_openPointsSubspaceHom`: the restriction of `E` to an open part
  of its relatively perfect locus is relatively perfect (Theorem 6.16, (3) ⇒ (1)).
* `exists_isOpen_isRelPerf_baseChangeKernel`: there is an open `U ⊆ |S|` containing `FM(E)` such
  that, for the open subspace `j : U ⟶ S`, `E_j = L(j')^*E` is relatively perfect over each
  `Y_i ×_S U` (Proposition 12.8 and Theorem 6.16).
* `FMLocus_eq_image_ptsMap_openPointsSubspaceHom`: `FM(E) = |j|(FM(E_j))` for such an open subspace.
* `isEquivalenceOn_fibreTransform_of_point_eq_of_dbCoh`: whether the fibre transform is an
  equivalence does not depend on the representative of the point.
* `isOpen_FMLocus_and_preimage_FMLocus_eq_and_isEquivalenceOn_of_point_eq` and
  `isOpen_FMLocus_and_preimage_FMLocus_eq` (**Theorem 12.9**), from Lemma 12.2, Theorem 12.3,
  Proposition 12.8, Theorem 6.16 and Remark 2.7.
* `isOpen_FMLocus_fmLocus_and_preimage_eq` (**Theorem 1.2**), from Theorem 12.9, Theorem 12.3 and
  Corollary 12.4.

## Implementation notes

### Proof

`U = U₁ ∩ U₂`, the relatively perfect loci of Proposition 12.8
(`Openness.isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd`), is
open; `FM(E) ⊆ U` by Remark 2.7
(`Invariance.isRelPerfOver_of_isEquivalenceOn`); `E_j` is relatively perfect over each `Y_i
×_S U` by Theorem 6.16, (3) ⇒ (1), on the Noetherian algebraic space `U`, the fibre of `E_j` at `a :
Spec k ⟶ U` being the fibre of `E` at `j ∘ a` (`isRelPerfOverFst_baseChangeKernel_comp_iff`).  A
representative of a point of `U` factors through `j` (`exists_representative_openPointsSubspace`),
and the fibre transforms of `E_j` at `a` and of `E` at `j ∘ a` agree
(`mem_locus_baseChangeKernel_iff`).
Hence `FM(E) = |j|(FM(E_j))`, which is open by Theorem 12.3 on `U`, `|j|` being open.

For (2): `FM(L(t')^*E) ⊆ |t|⁻¹(FM(E))` holds for every kernel (`FMLocus_baseChangeKernel_subset`);
conversely, for `q ∈ |T|` with `t(q) ∈ FM(E) ⊆ U` and a representative `z` of `q`, `t ∘ z`
factors as `j ∘ a`, and Lemma 12.2 applied to `E_j` on `U` (`|j|` is injective) shows that the
fibre transform of `E_j` at `a`, which is that of `L(t')^*E` at `z`, is an equivalence.  The same
argument shows that whether the fibre transform of `E` at a representative of a point is an
equivalence does not depend on the representative.

The hypotheses "`Y₁`, `Y₂` Noetherian" of the statement follow from `S` Noetherian and `f_i`
proper.

### Non-vacuity

`FourierMukaiExamples/Openness/FibreTransform.lean`.

## References

* [GL26] Theorems 1.2 and 12.9.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 03BZ.
-/

public noncomputable section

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
theorem exists_representative_openPointsSubspace {X : AlgebraicSpaces B S hS} (W : Set (Pts X))
    (hW : IsOpen W) (x : Representative X) (hx : x.point ∈ W) :
    ∃ z : Representative (openPointsSubspace B S hS _ W hW),
      AlgebraicSpace.ofHom (z.hom ≫ openPointsSubspaceHom B S hS _ W hW) = x := by
  have hr : Set.range (ptsMap x.hom) ⊆ W := by
    rintro _ ⟨a, rfl⟩
    have h := (AlgebraicSpace.range_ptsMap x.hom).subset ⟨a, rfl⟩
    rw [AlgebraicSpace.ofHom_hom x] at h
    exact Set.mem_singleton_iff.1 h ▸ hx
  have h : (AlgebraicSpace.ofHom (openPointsSubspaceLift W hW x.hom hr)).hom ≫
    openPointsSubspaceHom B S hS _ W hW =
    x.hom :=
    (congrArg (fun m ↦ m ≫ openPointsSubspaceHom B S hS _ W hW) (AlgebraicSpace.hom_ofHom _)).trans
      (openPointsSubspaceLift_ι W hW x.hom hr)
  exact ⟨AlgebraicSpace.ofHom (openPointsSubspaceLift W hW x.hom hr),
    (congrArg (fun m ↦ AlgebraicSpace.ofHom m) h).trans (AlgebraicSpace.ofHom_hom x)⟩

section Theorem

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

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
  have hk := isNoetherianSpace_space x
  have hA₁ := isNoetherianSpace_of_isProperHom (pullback.snd f₁ x.hom) hk
    (isProperHom_snd hf₁)
  have hA₂ := isNoetherianSpace_of_isProperHom (pullback.snd f₂ x.hom) hk
    (isProperHom_snd hf₂)
  have hW := isNoetherianSpace_of_isProperHom
    (pullback.fst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)) hA₁
    (isProperHom_fst (isProperHom_snd hf₂))
  exact Invariance.isRelPerfOver_of_isEquivalenceOn (pullback.snd f₁ x.hom)
    (pullback.snd f₂ x.hom) hk hA₁ hA₂ (isProperHom_snd hf₁) (isProperHom_snd hf₂) _
    (dminusCoh_of_isPseudoCoherent hW
      (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ E hEq)
      (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ E hEpc))
    (Or.inl h)

/-- The cube map `Y₁ ×_{S'} Y₂ ×_{S'} T ⟶ Y₁ ×_{S'} Y₂` of a flat `t : T ⟶ S'` is flat. -/
theorem isFlatHom_cubeMap {T : AlgebraicSpaces B S hS} (t : T ⟶ S') (ht : IsFlatHom t) :
    IsFlatHom (cubeMap f₁ f₂ t) :=
  IntegralTransform.isFlatHom_of_isPullback (isPullback_cubeMap_fst f₁ f₂ t).flip
    (IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ t).flip ht)

/-- **Relative perfectness over `Y₁` on an open part of the locus** (Theorem 6.16, (3) ⇒ (1)): if
`W` is an open subset of `|S'|` in the relatively perfect locus of `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` over
`Y₁`, then the restriction of `E` to `W` is relatively perfect over `Y₁ ×_{S'} W`. -/
theorem isRelPerfOverFst_baseChangeKernel_openPointsSubspaceHom (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E) (W : Set (Pts S')) (hW : IsOpen W)
    (hsub : W ⊆ relPerfLocusFst f₁ f₂ E) :
    IsRelPerfOverFst (pullback.snd f₁ (openPointsSubspaceHom B S hS _ W hW))
      (pullback.snd f₂ (openPointsSubspaceHom B S hS _ W hW))
      (IntegralTransform.baseChangeKernel f₁ f₂ (openPointsSubspaceHom B S hS _ W hW) E) := by
  have hEj : DbCoh _ (IntegralTransform.baseChangeKernel f₁ f₂ (openPointsSubspaceHom B S hS _ W hW)
    E) :=
    dbCoh_pull (isFlatHom_cubeMap f₁ f₂ _ (isFlatHom_openPointsSubspaceHom W hW)) hE
  refine ((isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae _ _
    (isNoetherianSpace_openPointsSubspace W hW hS') (isProperHom_snd hf₁) (isProperHom_snd hf₂)
    (IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₂ _) hfl₂)
    hEj).out 3 1).1 fun x' ↦ ?_
  refine (isRelPerfOverFst_baseChangeKernel_comp_iff f₁ f₂ _ x'.hom).2 ?_
  have h := (relPerfLocusFst_eq_forall f₁ f₂ hS' hf₁ hf₂ hfl₂ hE).subset
    (hsub ((range_ptsMap_openPointsSubspaceHom W hW).subset ⟨x'.point, rfl⟩))
  exact (isRelPerfOver_baseChangeKernel_congr f₁ f₂ (AlgebraicSpace.hom_ofHom _) E).1.1
    (h (AlgebraicSpace.ofHom (x'.hom ≫ openPointsSubspaceHom B S hS _ W hW))
      (point_ofHom_comp x' _))

/-- **Relative perfectness over `Y₂` on an open part of the locus** (Theorem 6.16, (3) ⇒ (1)): if
`W` is an open subset of `|S'|` in the relatively perfect locus of `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` over
`Y₂`, then the restriction of `E` to `W` is relatively perfect over `Y₂ ×_{S'} W`. -/
theorem isRelPerfOverSnd_baseChangeKernel_openPointsSubspaceHom (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E) (W : Set (Pts S')) (hW : IsOpen W)
    (hsub : W ⊆ relPerfLocusSnd f₁ f₂ E) :
    IsRelPerfOverSnd (pullback.snd f₁ (openPointsSubspaceHom B S hS _ W hW))
      (pullback.snd f₂ (openPointsSubspaceHom B S hS _ W hW))
      (IntegralTransform.baseChangeKernel f₁ f₂ (openPointsSubspaceHom B S hS _ W hW) E) := by
  have hEj : DbCoh _ (IntegralTransform.baseChangeKernel f₁ f₂ (openPointsSubspaceHom B S hS _ W hW)
    E) :=
    dbCoh_pull (isFlatHom_cubeMap f₁ f₂ _ (isFlatHom_openPointsSubspaceHom W hW)) hE
  refine ((isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae _ _
    (isNoetherianSpace_openPointsSubspace W hW hS') (isProperHom_snd hf₁)
    (IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ _) hfl₁)
    (isProperHom_snd hf₂) hEj).out 3 1).1 fun x' ↦ ?_
  refine (isRelPerfOverSnd_baseChangeKernel_comp_iff f₁ f₂ _ x'.hom).2 ?_
  have h := (relPerfLocusSnd_eq_forall f₁ f₂ hS' hf₁ hfl₁ hf₂ hE).subset
    (hsub ((range_ptsMap_openPointsSubspaceHom W hW).subset ⟨x'.point, rfl⟩))
  exact (isRelPerfOver_baseChangeKernel_congr f₁ f₂ (AlgebraicSpace.hom_ofHom _) E).2.1
    (h (AlgebraicSpace.ofHom (x'.hom ≫ openPointsSubspaceHom B S hS _ W hW))
      (point_ofHom_comp x' _))

/-- **The open neighbourhood of `FM(E)` on which `E` is relatively perfect** (used for
Theorem 12.9, `thm:fm_locus_weak_approx`): let `f_i : Y_i ⟶ S'` be proper flat with `S'` Noetherian
and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  There is an open `U ⊆ |S'|` with `FM(E) ⊆ U` such that, for the
open subspace `j : U ⟶ S'`, `L(j')^*E` is relatively perfect over each `Y_i ×_{S'} U`.
`U = U₁ ∩ U₂` (Proposition 12.8); Remark 2.7
(`Invariance.isRelPerfOver_of_isEquivalenceOn`); Theorem 6.16, (3) ⇒ (1). -/
theorem exists_isOpen_isRelPerf_baseChangeKernel (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E) :
    ∃ (W : Set (Pts S')) (hW : IsOpen W), FMLocus f₁ f₂ E ⊆ W ∧
      IsRelPerfOverFst (pullback.snd f₁ (openPointsSubspaceHom B S hS _ W hW))
          (pullback.snd f₂ (openPointsSubspaceHom B S hS _ W hW))
          (IntegralTransform.baseChangeKernel f₁ f₂ (openPointsSubspaceHom B S hS _ W hW) E) ∧
        IsRelPerfOverSnd (pullback.snd f₁ (openPointsSubspaceHom B S hS _ W hW))
          (pullback.snd f₂ (openPointsSubspaceHom B S hS _ W hW))
          (IntegralTransform.baseChangeKernel f₁ f₂ (openPointsSubspaceHom B S hS _ W hW) E) := by
  obtain ⟨hU₁, hU₂⟩ := isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd f₁ f₂ hS' hf₁ hfl₁
    hf₂ hfl₂ hE
  refine ⟨_, hU₁.inter hU₂, ?_,
    isRelPerfOverFst_baseChangeKernel_openPointsSubspaceHom f₁ f₂ hS' hf₁ hf₂ hfl₂ hE _ _
      Set.inter_subset_left,
    isRelPerfOverSnd_baseChangeKernel_openPointsSubspaceHom f₁ f₂ hS' hf₁ hfl₁ hf₂ hE _ _
      Set.inter_subset_right⟩
  rintro p ⟨x, hx, hxE⟩
  obtain ⟨h1, h2⟩ := isRelPerf_fibre_of_isEquivalenceOn f₁ f₂ hf₁ hf₂ hE.1.2 hE.2 x hxE
  exact ⟨⟨x, hx, h1⟩, ⟨x, hx, h2⟩⟩

/-- **`FM(E)` is the image of the locus of a restriction**: if `W` is an open subset of `|S'|` with
`FM(E) ⊆ W` and `j : W ⟶ S'` is the open subspace, then `FM(E) = |j|(FM(L(j')^*E))`. -/
theorem FMLocus_eq_image_ptsMap_openPointsSubspaceHom (E : D B S hS (pullback f₁ f₂))
    (W : Set (Pts S'))
    (hW : IsOpen W) (hsub : FMLocus f₁ f₂ E ⊆ W) :
    FMLocus f₁ f₂ E = ptsMap (openPointsSubspaceHom B S hS _ W hW) ''
      FMLocus (pullback.snd f₁ (openPointsSubspaceHom B S hS _ W hW))
        (pullback.snd f₂ (openPointsSubspaceHom B S hS _ W hW))
        (IntegralTransform.baseChangeKernel f₁ f₂ (openPointsSubspaceHom B S hS _ W hW) E) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro p ⟨x, hx, hxE⟩
    obtain ⟨z, rfl⟩ := exists_representative_openPointsSubspace W hW x (hsub ⟨x, rfl, hxE⟩)
    exact ⟨z.point, ⟨z, rfl, (mem_locus_baseChangeKernel_iff f₁ f₂ _ true E z).2 hxE⟩,
      (point_ofHom_comp z _).symm.trans hx⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact FMLocus_baseChangeKernel_subset f₁ f₂ (openPointsSubspaceHom B S hS _ W hW) E hq

/-- **Independence of the representative** (used for Theorem 12.9, `thm:fm_locus_weak_approx`): let
`f_i : Y_i ⟶ S'` be proper flat with `S'` Noetherian and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  If the fibre
transform of `E` at a representative of a point is an equivalence on `D_qc`, so is the fibre
transform at every other representative: Lemma 12.2 on the open subspace of
`exists_isOpen_isRelPerf_baseChangeKernel`. -/
theorem isEquivalenceOn_fibreTransform_of_point_eq_of_dbCoh (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E) (x y : Representative S')
    (hxy : x.point = y.point)
    (hx : IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom E)) :
    IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ y.hom E) := by
  obtain ⟨W, hW, hsub, hr1, hr2⟩ := exists_isOpen_isRelPerf_baseChangeKernel f₁ f₂ hS' hf₁ hfl₁
    hf₂ hfl₂ hE
  have hEj : DbCoh _ (IntegralTransform.baseChangeKernel f₁ f₂ (openPointsSubspaceHom B S hS _ W hW)
    E) :=
    dbCoh_pull (isFlatHom_cubeMap f₁ f₂ _ (isFlatHom_openPointsSubspaceHom W hW)) hE
  have hxW : x.point ∈ W := hsub ⟨x, rfl, hx⟩
  obtain ⟨zx, rfl⟩ := exists_representative_openPointsSubspace W hW x hxW
  obtain ⟨zy, rfl⟩ := exists_representative_openPointsSubspace W hW y (hxy ▸ hxW)
  have hz : zx.point = zy.point :=
    (isOpenEmbedding_ptsMap_openPointsSubspaceHom W hW).injective
      ((point_ofHom_comp zx _).symm.trans (hxy.trans (point_ofHom_comp zy _)))
  -- the fibre of `L(j')^*E` at `z` is the fibre of `E` at `j ∘ z`
  exact (mem_locus_baseChangeKernel_iff f₁ f₂ _ true E zy).1
    ((fFOrEquivOn_fibreTransform_iff_of_point_eq _ _
      (isNoetherianSpace_openPointsSubspace W hW hS')
      (isProperHom_snd hf₁)
      (IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ _) hfl₁)
      (isProperHom_snd hf₂)
      (IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₂ _) hfl₂) _
      hEj.1.2 hEj.2 hr1 hr2 true zx zy hz).1
      ((mem_locus_baseChangeKernel_iff f₁ f₂ _ true E zx).2 hx))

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
    IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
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
    f₁ f₂ hS' hf₁ hfl₁
    hf₂ hfl₂ hE
  have hEj : DbCoh _ (IntegralTransform.baseChangeKernel f₁ f₂ (openPointsSubspaceHom B S hS _ W hW)
    E) :=
    dbCoh_pull (isFlatHom_cubeMap f₁ f₂ _ (isFlatHom_openPointsSubspaceHom W hW)) hE
  have indep := isEquivalenceOn_fibreTransform_of_point_eq_of_dbCoh f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂
    hE
  refine ⟨?_, fun T t ↦ Set.Subset.antisymm ?_
    (FMLocus_baseChangeKernel_subset f₁ f₂ t E), indep⟩
  · rw [FMLocus_eq_image_ptsMap_openPointsSubspaceHom f₁ f₂ E W hW hsub]
    exact (isOpenEmbedding_ptsMap_openPointsSubspaceHom W hW).isOpenMap _
      (isOpen_FMLocus_and_isOpen_fmLocus _ _ (isNoetherianSpace_openPointsSubspace W hW hS')
        (isProperHom_snd hf₁)
        (IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ _) hfl₁)
        (isProperHom_snd hf₂)
        (IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₂ _) hfl₂) _
        hEj.1.2 hEj.2 hr1 hr2).1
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
theorem isOpen_FMLocus_and_preimage_FMLocus_eq
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : DbCoh _ E) :
    IsOpen (FMLocus f₁ f₂ E) ∧
      ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'),
        ptsMap t ⁻¹' FMLocus f₁ f₂ E =
          FMLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
            (IntegralTransform.baseChangeKernel f₁ f₂ t E) :=
  have h := isOpen_FMLocus_and_preimage_FMLocus_eq_and_isEquivalenceOn_of_point_eq f₁ f₂ hS'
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
theorem isOpen_FMLocus_fmLocus_and_preimage_eq
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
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
  ⟨isOpen_FMLocus_and_preimage_FMLocus_eq f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK, fun h1 h2 ↦
    ⟨(isOpen_FMLocus_and_isOpen_fmLocus f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hK.1.2 hK.2 h1 h2).2,
      fun _ t ↦ (preimage_fmLocus_eq_and_preimage_FMLocus_eq f₁ f₂ t hS' hf₁ hfl₁ hf₂ hfl₂ K
        hK.1.2 hK.2 h1 h2).1⟩⟩

end FourierMukai.Openness
