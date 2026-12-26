/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.Adjoints.AdjointKernel
import FourierMukai.Openness.ConeSupport
import FourierMukai.Equivalence.DescentFaithfullyFlat
import FourierMukai.Openness.Locus.CompactGenerator
import FourierMukai.Examples.EllipticFibration.Coherence
import FourierMukai.AlgebraicSpace.Points.ClosedPoints
import FourierMukai.AlgebraicSpace.Points.DerivedFibreSupport
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback

/-!
# GL26 Theorem 12.3: openness of the loci `FM(K)` and `fm(K)`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12,
**Theorem 12.3** (`thm:openness_for_equivalence_fullfaithful_dbcoh`): in Setup 2.20, for
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i`, the loci `FM(K)`
and `fm(K)` (Definition 12.1) are open in `|S'|`.

## What is proved

* `fibre_iff_isIso_pull_unit`: for `t : T ⟶ S'` quasi-affine with `T` Noetherian, the adjunction
  `Φ_K ⊣ Φ_{K'}` over `S'` (`Equivalence.descentAdj`, unit `η`, counit `ε`) and compact
  generators `G_i` of `D_qc(Y_i)`: `Φ_{L(t')^*K}` is fully faithful on `D_qc` iff `Lt₁^*(η_{G₁})`
  is invertible, and an equivalence iff moreover `Lt₂^*(ε_{G₂})` is invertible.
* `isOpen_FMLocus_and_isOpen_fmLocus`: **Theorem 12.3**.

## Proof, and the boundedness hypotheses it uses

Let `Φ_K ⊣ Φ_{K'}` be the adjunction of Proposition 9.3 on `D_qc`, `G_i` compact generators of
`D_qc(Y_i)`, `C₁ = cone(η_{G₁})`, `C₂ = cone(ε_{G₂})`.

1. *The cones lie in `D^b_coh`*, which is shown **before** Lemma 2.9 is used: `G_i` is perfect,
   hence in `D^b_coh(Y_i)`; `Φ_K(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)` because `K` is relatively perfect over
   `Y₁` (Proposition 6.8, `BaseChange.transformOver_preserves_dbCoh_of_isRelativelyPerfect`);
   `Φ_{K'}(D^b_coh(Y₂)) ⊆ D^b_coh(Y₁)` is Corollary 9.4
   (`BaseChange.dbCoh_obj_of_adjunction_transformOver`); and `D^b_coh` is
   closed under cones (`BaseChange.dbCoh_obj₃`).
2. *At a representative `t : Spec k ⟶ S'`* (quasi-affine, Stacks 09TF; not flat in general), with
   the adjunction `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` (`Equivalence.baseChangeDescentAdj`, unit `η'`,
   counit `ε'`): `Lt_i^*G_i` is a compact generator of `D_qc(Y_i ×_{S'} Spec k)`
   (`Openness.isCompactGeneratorQc_pull`), so by GL26 Lemma 2.5 `Φ_{L(t')^*K}` is fully faithful iff
   `η'_{Lt₁^*G₁}` is invertible, and an equivalence iff moreover `ε'_{Lt₂^*G₂}` is; by
   `eq:ff_descent1`, `eq:ff_descent2` (`Equivalence.eq_ff_descent`) these are `Lt₁^*(η_{G₁})` and
   `Lt₂^*(ε_{G₂})`, which are invertible iff `Lt₁^*C₁ ≅ 0`, `Lt₂^*C₂ ≅ 0`.
3. Lemma 2.9 for `C_i ∈ D^b_coh(Y_i)` and the closedness of `f_i` give the loci as complements of
   closed sets (`Openness.loci_eq_compl_of_cones`).

No object is pulled back along a non-flat `t` before its boundedness is known: step 2 only pulls
back the triangles defining `C_i`, and Lemma 2.9 is applied to `C_i ∈ D^b_coh(Y_i)` (step 1).
`L(t')^*K` is quasi-perfect over `Y₂ ×_{S'} Spec k` by Proposition 6.2 applied to a
pseudo-coherent object which is relatively perfect over `Y₂ ×_{S'} Spec k`
(`BaseChange.isRelPerfOverSnd_baseChangeKernel`, `t` quasi-affine).

As in GL26, the arrows are compared (`eq_ff_descent`), step 2 holds for every representative,
and the independence of the representative is that of `Lt_i^*C_i ≅ 0` (`isZero_pull_fst_iff`).

## Implementation notes

The proof uses Lemma 9.2 (`BaseChange.isIso_relativeDualBaseChange`), Corollary 9.4
(`BaseChange.dbCoh_obj_of_adjunction_transformOver`), Lemma 3.2
(`AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom`), Proposition 6.2
(`BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), Proposition 3.12, (3) ⇒ (1)
(`Perfectness.perf_of_tensorPointBounded`) and Lemma 2.9
(`FourierMukai.AlgebraicSpace.supp_eq_derivedFibreSupport`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.Openness

open FourierMukai.AlgebraicSpace FourierMukai.BaseChange FourierMukai.CategoricalPreliminaries
  FourierMukai.Equivalence FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect
  FourierMukai.RelativelyQuasiPerfect FourierMukai.WeakApproximability

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Theorem

variable
  (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ T : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **The fibre transform at a quasi-affine `t`, through the unit and counit over `S'`** (GL26,
proof of Theorem 12.3): in Setup 2.20 with `t : T ⟶ S'` quasi-affine (not necessarily flat) and
`T` Noetherian, let `K` be pseudo-coherent and relatively perfect over `Y₂`, `η`, `ε` the unit and
counit of `Φ_K ⊣ Φ_{K'}` on `D_qc` (`Equivalence.descentAdj`) and `G_i` compact generators of
`D_qc(Y_i)`.  Then `Φ_{L(t')^*K}` is fully faithful on `D_qc` iff `Lt₁^*(η_{G₁})` is invertible,
and an equivalence on `D_qc` iff `Lt₁^*(η_{G₁})` and `Lt₂^*(ε_{G₂})` are invertible.  GL26
Lemma 2.5 for the adjunction over `T` and the compact generators `Lt_i^*G_i`, and
`eq:ff_descent1`, `eq:ff_descent2`.  The hypotheses `hqp` (`K` quasi-perfect over `Y₂`) and `hKdb`
(`K ∈ D^b_coh`) follow from the others by Proposition 6.2; they are arguments so that the
adjunction can be named in the statement. -/
theorem fibre_iff_isIso_pull_unit (hS' : IsNoetherianSpace hZ S') (hT' : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : AlgebraicSpace.IsQuasiAffineHom t) (hY₁ : IsNoetherianSpace hZ Y₁)
    (hY₂ : IsNoetherianSpace hZ Y₂)
    (hW : IsNoetherianSpace hZ (pullback f₁ f₂)) (Kq : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hKpc : AlgebraicSpace.IsPseudoCoherent _ Kq.obj) (h2 : IsRelPerfOverSnd f₁ f₂ Kq.obj)
    (hqp : IsQuasiPerfect (pullback.snd f₁ f₂) Kq.obj) (hKdb : DbCoh _ Kq.obj)
    {G₁ : (Dqc Y₁).FullSubcategory} (hG₁ : IsCompactGeneratorQc G₁)
    {G₂ : (Dqc Y₂).FullSubcategory} (hG₂ : IsCompactGeneratorQc G₂) :
    let adj := descentAdj
      hZ f₁ f₂ hY₂ hW hf₁ hf₂ Kq hqp
    (FullyFaithfulOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t Kq.obj) ↔
        IsIso ((pull (pullback.fst f₁ t)).map (adj.unit.app G₁).hom)) ∧
      (IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t Kq.obj) ↔
        IsIso ((pull (pullback.fst f₁ t)).map (adj.unit.app G₁).hom) ∧
          IsIso ((pull (pullback.fst f₂ t)).map (adj.counit.app G₂).hom)) := by
  have hY₁T := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ t) hT'
    (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₂ t) hT'
    (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom hZ
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hY₂T
    (isProperHom_snd (isProperHom_snd hf₁))
  have : HasCoproducts.{u} (Dqc (pullback f₁ t)).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS) _ _
  have : HasCoproducts.{u} (Dqc (pullback f₂ t)).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS) _ _
  have : (Dqc (pullback f₂ t)).IsClosedUnderIsomorphisms :=
    AlgebraicSpace.isClosedUnderIsomorphisms_dqc _
  -- `L(t')^*K` is quasi-perfect over `Y₂ ×_{S'} T` (Proposition 6.2)
  have h2T := isRelPerfOverSnd_baseChangeKernel hZ
    f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ ht h2
  have hKTm : DminusCoh _ (IntegralTransform.baseChangeKernel f₁ f₂ t Kq.obj) :=
    BaseChange.dminusCoh_of_isPseudoCoherent hZ hWT
      (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ Kq.obj
      Kq.property)
      (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ Kq.obj hKpc)
  have hqpT : IsQuasiPerfect (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
      (IntegralTransform.baseChangeKernel f₁ f₂ t Kq.obj) :=
    (FourierMukai.BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh hZ _ hY₂T hWT
        (isProperHom_snd (isProperHom_snd hf₁)) _ hKTm).1.1 h2T
  have hdesc := eq_ff_descent
    hZ f₁ f₂ t hY₁ hY₂ hW hY₁T hY₂T hWT hf₁
    hfl₁ hf₂ hfl₂ ht Kq hqp hKdb h2 hqpT
  intro adj
  let KT : (Dqc (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).FullSubcategory :=
    (pullQc (cubeMap f₁ f₂ t)).obj Kq
  let F' := pullQc (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) ⋙
    tensorQcRight KT ⋙
      pushQc (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
        (IntegralTransform.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
        (IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
  let adj' : F' ⊣ _ := baseChangeDescentAdj
    hZ f₁ f₂ t hY₂ hW hY₁T hY₂T hWT hf₁ hf₂ hfl₁ ht
    Kq hKdb h2 hqpT
  let e' := fibreTransformDqcIso f₁ f₂ t
    (IntegralTransform.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
    (IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁))) Kq
  -- `Φ_{L(t')^*K}` preserves compact objects, and `Lt_i^*G_i` are compact generators
  have hFc' : ∀ A : (Dqc (pullback f₁ t)).FullSubcategory, IsCompactAb.{u} A →
      IsCompactAb.{u} (F'.obj A) :=
    transform_isCompactAb
      hZ (pullback.snd f₁ t) (pullback.snd f₂ t) hY₁T hY₂T hWT (isProperHom_snd hf₁)
      (IntegralTransform.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
      (IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁))) KT
      (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ Kq.obj hKpc) h2T
  obtain ⟨hq₁, hG₁T⟩ := isCompactGeneratorQc_pull hZ
    (pullback.fst f₁ t) (AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₁ t).flip) ht)
    hY₁T.1 hY₁T.2.1 hY₁.1 hY₁.2.1 G₁ hG₁
  obtain ⟨hq₂, hG₂T⟩ := isCompactGeneratorQc_pull hZ
    (pullback.fst f₂ t) (AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₂ t).flip) ht)
    hY₂T.1 hY₂T.2.1 hY₂.1 hY₂.2.1 G₂ hG₂
  have hg₁ : IsCompactAb.{u} ((pullQcP (pullback.fst f₁ t)).obj G₁) ∧
      IsZeroDetecting ((pullQcP (pullback.fst f₁ t)).obj G₁) :=
    isCompactAb_and_isZeroDetecting hG₁T
  have hg₂ : IsCompactAb.{u} ((pullQcP (pullback.fst f₂ t)).obj G₂) ∧
      IsZeroDetecting ((pullQcP (pullback.fst f₂ t)).obj G₂) :=
    isCompactAb_and_isZeroDetecting hG₂T
  -- Lemma 10.9, last claim, over `T`
  obtain ⟨hff, heq⟩ := fullyFaithful_iff_and_isEquivalence_iff_generator adj' hFc' hg₁.1 hg₁.2
    hg₂.1 hg₂.2
  -- isomorphisms of `D_qc` are isomorphisms of `D(𝒪)`
  have hι₁ : ∀ {E E' : (Dqc Y₁).FullSubcategory} (φ : E ⟶ E'),
      IsIso ((pullQcP (pullback.fst f₁ t)).map φ) ↔
        IsIso ((pull (pullback.fst f₁ t)).map φ.hom) := fun {E E'} φ =>
    ⟨fun h => @Functor.map_isIso _ _ _ _ _ _ (Dqc (pullback f₁ t)).ι _ h, fun h =>
      have : IsIso ((Dqc (pullback f₁ t)).ι.map ((pullQcP (pullback.fst f₁ t)).map φ)) := h
      isIso_of_reflects_iso _ (Dqc (pullback f₁ t)).ι⟩
  have hι₂ : ∀ {E E' : (Dqc Y₂).FullSubcategory} (φ : E ⟶ E'),
      IsIso ((pullQcP (pullback.fst f₂ t)).map φ) ↔
        IsIso ((pull (pullback.fst f₂ t)).map φ.hom) := fun {E E'} φ =>
    ⟨fun h => @Functor.map_isIso _ _ _ _ _ _ (Dqc (pullback f₂ t)).ι _ h, fun h =>
      have : IsIso ((Dqc (pullback f₂ t)).ι.map ((pullQcP (pullback.fst f₂ t)).map φ)) := h
      isIso_of_reflects_iso _ (Dqc (pullback f₂ t)).ι⟩
  have hu : IsIso (adj'.unit.app ((pullQcP (pullback.fst f₁ t)).obj G₁)) ↔
      IsIso ((pull (pullback.fst f₁ t)).map (adj.unit.app G₁).hom) :=
    (hdesc.1 G₁).symm.trans (hι₁ _)
  have hc : IsIso (adj'.counit.app ((pullQcP (pullback.fst f₂ t)).obj G₂)) ↔
      IsIso ((pull (pullback.fst f₂ t)).map (adj.counit.app G₂).hom) :=
    (hdesc.2 G₂).symm.trans (hι₂ _)
  exact ⟨((fullyFaithfulOn_iff_of_iso e' le_rfl).trans
      (fullyFaithfulOn_iff_of_forall (fun X => X.property) (fun Y => Y.property))).trans
        (hff.trans hu),
    ((isEquivalenceOn_iff_of_iso e' le_rfl le_rfl).trans
      (isEquivalenceOn_iff_of_forall (fun X => X.property) (fun Y => Y.property))).trans
        (heq.trans (and_congr hu hc))⟩

/-- **Theorem 12.3** (`thm:openness_for_equivalence_fullfaithful_dbcoh`): in Setup 2.20, for
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i`, `FM(K)` and
`fm(K)` are open in `|S'|`.  Proof (module docstring): with `η`, `ε` the unit and counit of
`Φ_K ⊣ Φ_{K'}` on `D_qc` and `G_i` compact generators, the cones `C₁ = cone(η_{G₁})`,
`C₂ = cone(ε_{G₂})` lie in `D^b_coh(Y_i)` (Proposition 6.8, Corollary 9.4), and
`fm(K) = |S'| ∖ f₁(Supp C₁)`, `FM(K) = |S'| ∖ (f₁(Supp C₁) ∪ f₂(Supp C₂))`
(`fibre_iff_isIso_pull_unit`, `loci_eq_compl_of_cones`).

Source statement: "Consider \Cref{setup:fm_cube_pullback}.  Let
$K\in D_{qc}(Y_1 \times_{S} Y_2)$ be pseudocoherent and relatively perfect over each $Y_i$.  Then
the collection of $p\in |S|$, for which $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ along some
representative $t$ of $p$ is an equivalence (resp. fully faithful) on $D_{qc}$, is an open subset
of $|S|$." -/
@[paper GL26 "thm:openness_for_equivalence_fullfaithful_dbcoh"]
theorem isOpen_FMLocus_and_isOpen_fmLocus (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (pullback f₁ f₂)) (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    IsOpen (FMLocus f₁ f₂ K) ∧ IsOpen (fmLocus f₁ f₂ K) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  have hKm : DminusCoh _ K := BaseChange.dminusCoh_of_isPseudoCoherent hZ hW hKq hKpc
  have hqp : IsQuasiPerfect (pullback.snd f₁ f₂) K :=
    (FourierMukai.BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh hZ _ hY₂ hW
        (isProperHom_snd hf₁) K hKm).1.1 h2
  have hKdb : DbCoh _ K := (FourierMukai.BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh
    hZ _
      hY₂ hW (isProperHom_snd hf₁) K hKm).2 h2
  obtain ⟨G₁, hG₁⟩ := exists_isCompactGeneratorQc Y₁ hY₁.1 hZ hY₁.2.1
  obtain ⟨G₂, hG₂⟩ := exists_isCompactGeneratorQc Y₂ hY₂.1 hZ hY₂.2.1
  let G₁' : (Dqc Y₁).FullSubcategory := G₁
  let G₂' : (Dqc Y₂).FullSubcategory := G₂
  -- the fibres, through the unit and counit; of the adjunction `Φ_K ⊣ Φ_{K'}` only this is used
  have key := fun x : Representative S' =>
    fibre_iff_isIso_pull_unit
      hZ f₁ f₂ x.hom hS'
      (isNoetherianSpace_space hZ x) hf₁ hfl₁ hf₂ hfl₂
      (AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1 x) hY₁ hY₂ hW Kq hKpc h2 hqp hKdb
        hG₁ hG₂
  dsimp only at key
  generalize descentAdj hZ f₁ f₂ hY₂ hW hf₁ hf₂ Kq hqp = adj at key
  let e := transformDqcIso f₁ f₂
    (IntegralTransform.isQuasiCompact_of_isProper (isProperHom_snd hf₁))
    (IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_snd hf₁)) Kq
  -- `Φ_K` and `Φ_{K'}` preserve `D^b_coh` (Proposition 6.8, Corollary 9.4)
  have hDb : ∀ A, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ K).obj A) :=
    transformOver_preserves_dbCoh_of_isRelativelyPerfect
      hZ f₁ f₂ hS' hf₁ hf₂ hKq hKpc h1
  have hR := fun A hA => FourierMukai.BaseChange.dbCoh_obj_of_adjunction_transformOver
      hZ f₁ f₂ hS' hf₁
    hf₂ K hKq hKpc h2 _ e _ adj A hA
  -- the cones of `η_{G₁}`, `ε_{G₂}` lie in `D^b_coh`
  have hG₁db : DbCoh Y₁ G₁'.obj := Perfectness.perf_le_dbCoh hY₁.1 _
    ((AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Y₁ hY₁.1 hY₁.2.1 G₁).1 hG₁.1)
  have hG₂db : DbCoh Y₂ G₂'.obj := Perfectness.perf_le_dbCoh hY₂.1 _
    ((AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Y₂ hY₂.1 hY₂.2.1 G₂).1 hG₂.1)
  obtain ⟨C₁, g₁, k₁, hT₁⟩ := distinguished_cocone_triangle (adj.unit.app G₁').hom
  obtain ⟨C₂, g₂, k₂, hT₂⟩ := distinguished_cocone_triangle (adj.counit.app G₂').hom
  have hC₁ : DbCoh Y₁ C₁ := BaseChange.dbCoh_obj₃ hT₁ hG₁db (hR _ (hDb _ hG₁db))
  have hC₂ : DbCoh Y₂ C₂ := BaseChange.dbCoh_obj₃ hT₂ (hDb _ (hR _ hG₂db)) hG₂db
  -- the pullbacks of the two triangles
  have hz₁ : ∀ x : Representative S',
      IsIso ((pull (pullback.fst f₁ x.hom)).map (adj.unit.app G₁').hom) ↔
        IsZero ((pull (pullback.fst f₁ x.hom)).obj C₁) := fun x =>
    (Triangle.isZero₃_iff_isIso₁ _ ((pull (pullback.fst f₁ x.hom)).map_distinguished _ hT₁)).symm
  have hz₂ : ∀ x : Representative S',
      IsIso ((pull (pullback.fst f₂ x.hom)).map (adj.counit.app G₂').hom) ↔
        IsZero ((pull (pullback.fst f₂ x.hom)).obj C₂) := fun x =>
    (Triangle.isZero₃_iff_isIso₁ _ ((pull (pullback.fst f₂ x.hom)).map_distinguished _ hT₂)).symm
  have r := loci_eq_compl_of_cones hZ f₁ f₂ hS'
    hf₁ hf₂ K hC₁ hC₂ (fun x => (key x).1.trans (hz₁ x))
    (fun x => (key x).2.trans (and_congr (hz₁ x) (hz₂ x)))
  exact ⟨r.2.2.1, r.2.2.2⟩

end Theorem

end FourierMukai.Openness
