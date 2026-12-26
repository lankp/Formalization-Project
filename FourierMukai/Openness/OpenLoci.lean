/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.Adjoints.AdjointKernel
public import FourierMukai.Openness.ConeSupport
public import FourierMukai.Equivalence.DescentFaithfullyFlat
public import FourierMukai.Openness.Locus.CompactGenerator
public import FourierMukai.Examples.EllipticFibration.Coherence
public import FourierMukai.AlgebraicSpace.Points.ClosedPoints
public import FourierMukai.AlgebraicSpace.Points.DerivedFibreSupport
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback

/-!
# GL26 Theorem 12.3: openness of the loci `FM(K)` and `fm(K)`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12,
**Theorem 12.3** (`thm:openness_for_equivalence_fullfaithful_dbcoh`): in Setup 2.20, for
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i`, the loci `FM(K)`
and `fm(K)` (Definition 12.1) are open in `|S'|`.

## Main results

* `fibre_iff_isIso_pull_unit`: for `t : T ⟶ S'` quasi-affine with `T` Noetherian, the adjunction
  `Φ_K ⊣ Φ_{K'}` over `S'` (`Equivalence.descentAdj`, unit `η`, counit `ε`) and compact
  generators `G_i` of `D_qc(Y_i)`: `Φ_{L(t')^*K}` is fully faithful on `D_qc` iff `Lt₁^*(η_{G₁})`
  is invertible, and an equivalence iff moreover `Lt₂^*(ε_{G₂})` is invertible.
* `isOpen_FMLocus_and_isOpen_fmLocus`: **Theorem 12.3**.

## Implementation notes

### Proof

Let `Φ_K ⊣ Φ_{K'}` be the adjunction of Proposition 9.3 on `D_qc`, `G_i` compact generators of
`D_qc(Y_i)`, `C₁ = cone(η_{G₁})`, `C₂ = cone(ε_{G₂})`.

1. *The cones lie in `D^b_coh`*: `G_i` is perfect, hence in `D^b_coh(Y_i)`;
   `Φ_K(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)` because `K` is relatively perfect over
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

`L(t')^*K` is quasi-perfect over `Y₂ ×_{S'} Spec k` by Proposition 6.2 applied to a
pseudo-coherent object which is relatively perfect over `Y₂ ×_{S'} Spec k`
(`BaseChange.isRelPerfOverSnd_baseChangeKernel`, `t` quasi-affine).

Step 2 compares the arrows (`eq_ff_descent`) and holds for every representative; the independence of
the representative is that of `Lt_i^*C_i ≅ 0` (`isZero_pull_fst_iff`).

The proof uses Lemma 9.2 (`BaseChange.isIso_relativeDualBaseChange`), Corollary 9.4
(`BaseChange.dbCoh_obj_of_adjunction_transformOver`), Lemma 3.2
(`AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom`), Proposition 6.2
(`BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), Proposition 3.12, (3) ⇒ (1)
(`Perfectness.perf_of_tensorPointBounded`) and Lemma 2.9
(`FourierMukai.AlgebraicSpace.supp_eq_derivedFibreSupport`).

## References

* [GL26] Theorem 12.3, Lemma 2.5.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 09TF.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.Openness

open FourierMukai.AlgebraicSpace FourierMukai.BaseChange FourierMukai.CategoricalPreliminaries
  FourierMukai.Equivalence FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect
  FourierMukai.RelativelyQuasiPerfect FourierMukai.WeakApproximability

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A morphism of `D_qc(Y)` is sent to an isomorphism by `Lg^* : D_qc(Y) ⥤ D_qc(X)` iff its
underlying morphism is by `Lg^* : D(𝒪_Y) ⥤ D(𝒪_X)`. -/
private theorem isIso_pullQcP_map_iff {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y)
    {E E' : (Dqc Y).FullSubcategory} (φ : E ⟶ E') :
    IsIso ((pullQcP g).map φ) ↔ IsIso ((pull g).map φ.hom) :=
  (ObjectProperty.isIso_hom_iff _).symm

/-- For `f : Y ⟶ S'` and a quasi-affine `t : T ⟶ S'`, the pullback of a compact generator of
`D_qc(Y)` to `Y ×_{S'} T` is compact and detects zero objects: the projection to `Y` is quasi-affine
(`Openness.isCompactGeneratorQc_pull`). -/
private theorem isCompactAb_and_isZeroDetecting_pull_fst
    {S' Y T : AlgebraicSpaces B S hS} (f : Y ⟶ S') (t : T ⟶ S')
    (ht : AlgebraicSpace.IsQuasiAffineHom t) (hY : IsNoetherianSpace Y)
    (hYT : IsNoetherianSpace (pullback f t)) {G : (Dqc Y).FullSubcategory}
    (hG : IsCompactGeneratorQc G) :
    IsCompactAb.{u} ((pullQcP (pullback.fst f t)).obj G) ∧
      IsZeroDetecting ((pullQcP (pullback.fst f t)).obj G) := by
  obtain ⟨_, hGT⟩ := isCompactGeneratorQc_pull
    (pullback.fst f t) (AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f t).flip) ht)
    hYT.1 hYT.2.1 hY.1 hY.2.1 G hG
  exact isCompactAb_and_isZeroDetecting hGT

section Theorem

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **The criterion of GL26 Lemma 2.5 for the fibre transform.**  Let `L(t')^*K` be pseudo-coherent
and relatively perfect over `Y₂ ×_{S'} T`, let `η'`, `ε'` be the unit and counit of an adjunction
`Φ_{L(t')^*K} ⊣ R` on `D_qc`, and let `H_i ∈ D_qc(Y_i ×_{S'} T)` be compact and detect zero objects.
Then `Φ_{L(t')^*K}` is fully faithful on `D_qc` iff `η'_{H₁}` is invertible, and an equivalence iff
`η'_{H₁}` and `ε'_{H₂}` are. -/
private theorem fibreTransform_iff_isIso_unit_counit (hY₁T : IsNoetherianSpace (pullback f₁ t))
    (hY₂T : IsNoetherianSpace (pullback f₂ t)) (hf₁ : IsProperHom f₁)
    (Kq : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hKpc : AlgebraicSpace.IsPseudoCoherent _ ((pullQc (cubeMap f₁ f₂ t)).obj Kq).obj)
    (h2T : IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
      ((pullQc (cubeMap f₁ f₂ t)).obj Kq).obj)
    (hp : Duality.IsQcqsHom (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)))
    {R : (Dqc (pullback f₂ t)).FullSubcategory ⥤ (Dqc (pullback f₁ t)).FullSubcategory}
    (adj' : BaseChange.transform (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
      (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hp.qc hp.qs
      ((pullQc (cubeMap f₁ f₂ t)).obj Kq) ⊣ R)
    {H₁ : (Dqc (pullback f₁ t)).FullSubcategory} (hH₁ : IsCompactAb.{u} H₁ ∧ IsZeroDetecting H₁)
    {H₂ : (Dqc (pullback f₂ t)).FullSubcategory} (hH₂ : IsCompactAb.{u} H₂ ∧ IsZeroDetecting H₂) :
    (FullyFaithfulOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t Kq.obj) ↔
        IsIso (adj'.unit.app H₁)) ∧
      (IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t Kq.obj) ↔
        IsIso (adj'.unit.app H₁) ∧ IsIso (adj'.counit.app H₂)) := by
  have : (Dqc (pullback f₂ t)).IsClosedUnderIsomorphisms :=
    AlgebraicSpace.isClosedUnderIsomorphisms_dqc _
  let e' := fibreTransformDqcIso f₁ f₂ t hp.qc hp.qs Kq
  obtain ⟨hff, heq⟩ := tfae_fFOrEquivOn_dqc_dbCoh_perf_generator (pullback.snd f₁ t)
    (pullback.snd f₂ t) hY₁T hY₂T (isProperHom_snd hf₁) _ hKpc h2T hp adj' hH₁.1 hH₁.2 hH₂.1 hH₂.2
  exact ⟨((fullyFaithfulOn_iff_of_iso e' le_rfl).trans
      (fullyFaithfulOn_iff_of_forall (fun X ↦ X.property) (fun Y ↦ Y.property))).trans hff,
    ((isEquivalenceOn_iff_of_iso e' le_rfl le_rfl).trans
      (isEquivalenceOn_iff_of_forall (fun X ↦ X.property) (fun Y ↦ Y.property))).trans heq⟩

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
theorem fibre_iff_isIso_pull_unit (hS' : IsNoetherianSpace S') (hT' : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : AlgebraicSpace.IsQuasiAffineHom t) (hY₁ : IsNoetherianSpace Y₁)
    (hY₂ : IsNoetherianSpace Y₂)
    (hW : IsNoetherianSpace (pullback f₁ f₂)) (Kq : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hKpc : AlgebraicSpace.IsPseudoCoherent _ Kq.obj) (h2 : IsRelPerfOverSnd f₁ f₂ Kq.obj)
    (hqp : IsQuasiPerfect (pullback.snd f₁ f₂) Kq.obj) (hKdb : DbCoh _ Kq.obj)
    {G₁ : (Dqc Y₁).FullSubcategory} (hG₁ : IsCompactGeneratorQc G₁)
    {G₂ : (Dqc Y₂).FullSubcategory} (hG₂ : IsCompactGeneratorQc G₂) :
    let adj := descentAdj
      f₁ f₂ hY₂ hW hf₁ hf₂ Kq hqp
    (FullyFaithfulOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t Kq.obj) ↔
        IsIso ((pull (pullback.fst f₁ t)).map (adj.unit.app G₁).hom)) ∧
      (IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t Kq.obj) ↔
        IsIso ((pull (pullback.fst f₁ t)).map (adj.unit.app G₁).hom) ∧
          IsIso ((pull (pullback.fst f₂ t)).map (adj.counit.app G₂).hom)) := by
  have hY₁T := isNoetherianSpace_of_isProperHom (pullback.snd f₁ t) hT'
    (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom (pullback.snd f₂ t) hT'
    (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hY₂T
    (isProperHom_snd (isProperHom_snd hf₁))
  -- `L(t')^*K` is quasi-perfect over `Y₂ ×_{S'} T` (Proposition 6.2)
  have h2T := isRelPerfOverSnd_baseChangeKernel f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ ht h2
  have hKTpc := AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback
    (cubeMap f₁ f₂ t) Kq.obj hKpc
  have hqpT : IsQuasiPerfect (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
      (IntegralTransform.baseChangeKernel f₁ f₂ t Kq.obj) :=
    (FourierMukai.BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh _ hY₂T hWT
        (isProperHom_snd (isProperHom_snd hf₁)) _ (dminusCoh_of_isPseudoCoherent hWT
          ((pullQc (cubeMap f₁ f₂ t)).obj Kq).property hKTpc)).1.1 h2T
  have hdesc := eq_ff_descent f₁ f₂ t hY₁ hY₂ hW hY₁T hY₂T hWT hf₁ hfl₁ hf₂ hfl₂ ht Kq hqp hKdb
    h2 hqpT
  intro adj
  have hG₁T := isCompactAb_and_isZeroDetecting_pull_fst f₁ t ht hY₁ hY₁T hG₁
  have hG₂T := isCompactAb_and_isZeroDetecting_pull_fst f₂ t ht hY₂ hY₂T hG₂
  -- Lemma 10.9, last claim, over `T`
  obtain ⟨hff, heq⟩ := fibreTransform_iff_isIso_unit_counit f₁ f₂ t hY₁T hY₂T hf₁ Kq hKTpc h2T
    (isQcqsHom_snd _ _ hY₂T hWT (isProperHom_snd hf₁))
    (baseChangeDescentAdj f₁ f₂ t hY₂ hW hY₁T hY₂T hWT hf₁ hf₂ hfl₁ ht Kq hKdb h2 hqpT)
    hG₁T hG₂T
  -- isomorphisms of `D_qc` are isomorphisms of `D(𝒪)`
  have hu := (hdesc.1 G₁).symm.trans (isIso_pullQcP_map_iff _ (adj.unit.app G₁))
  have hc := (hdesc.2 G₂).symm.trans (isIso_pullQcP_map_iff _ (adj.counit.app G₂))
  exact ⟨hff.trans hu, heq.trans (and_congr hu hc)⟩

/-- **The cones of the unit and of the counit** (GL26, proof of Theorem 12.3): for `K`
pseudo-coherent and relatively perfect over each `Y_i`, an adjunction `Φ_K ⊣ R` on `D_qc` with unit
`η` and counit `ε`, and `G_i ∈ D_qc(Y_i)` compact, there are `C_i ∈ D^b_coh(Y_i)` such that, for
every representative `x` of a point of `S'`, `Lx₁^*(η_{G₁})` is invertible iff `Lx₁^*C₁ ≅ 0`, and
`Lx₂^*(ε_{G₂})` is invertible iff `Lx₂^*C₂ ≅ 0`.  Here `C₁ = cone(η_{G₁})` and `C₂ = cone(ε_{G₂})`;
they lie in `D^b_coh` because `Φ_K` and `R` preserve it (Proposition 6.8, Corollary 9.4). -/
private theorem exists_dbCoh_cones_unit_counit (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (Kq : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hKpc : AlgebraicSpace.IsPseudoCoherent _ Kq.obj) (h1 : IsRelPerfOverFst f₁ f₂ Kq.obj)
    (h2 : IsRelPerfOverSnd f₁ f₂ Kq.obj)
    {F : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory}
    {R : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory}
    (e : F ⋙ (Dqc Y₂).ι ≅ (Dqc Y₁).ι ⋙ transformOver f₁ f₂ Kq.obj) (adj : F ⊣ R)
    {G₁ : (Dqc Y₁).FullSubcategory} (hG₁ : IsCompactGeneratorQc G₁)
    {G₂ : (Dqc Y₂).FullSubcategory} (hG₂ : IsCompactGeneratorQc G₂) :
    ∃ (C₁ : D B S hS Y₁) (C₂ : D B S hS Y₂), DbCoh Y₁ C₁ ∧ DbCoh Y₂ C₂ ∧
      ∀ x : Representative S',
        (IsIso ((pull (pullback.fst f₁ x.hom)).map (adj.unit.app G₁).hom) ↔
          IsZero ((pull (pullback.fst f₁ x.hom)).obj C₁)) ∧
        (IsIso ((pull (pullback.fst f₂ x.hom)).map (adj.counit.app G₂).hom) ↔
          IsZero ((pull (pullback.fst f₂ x.hom)).obj C₂)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have : (DbCoh Y₂).IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_dbCoh Y₂
  have hDb : ∀ A : (Dqc Y₁).FullSubcategory, DbCoh Y₁ A.obj → DbCoh Y₂ (F.obj A).obj := fun A hA ↦
    (DbCoh Y₂).prop_of_iso (e.app A).symm (transformOver_preserves_dbCoh_of_isRelativelyPerfect
      f₁ f₂ hS' hf₁ hf₂ Kq.property hKpc h1 A.obj hA)
  have hR := dbCoh_obj_of_adjunction_transformOver f₁ f₂ hS' hf₁ hf₂ Kq.obj Kq.property hKpc h2
    F e R adj
  have hG₁db : DbCoh Y₁ G₁.obj := Perfectness.perf_le_dbCoh hY₁.1 _ (hG₁.perf hY₁.1 hY₁.2.1)
  have hG₂db : DbCoh Y₂ G₂.obj := Perfectness.perf_le_dbCoh hY₂.1 _ (hG₂.perf hY₂.1 hY₂.2.1)
  obtain ⟨C₁, g₁, k₁, hT₁⟩ := distinguished_cocone_triangle (adj.unit.app G₁).hom
  obtain ⟨C₂, g₂, k₂, hT₂⟩ := distinguished_cocone_triangle (adj.counit.app G₂).hom
  exact ⟨C₁, C₂, dbCoh_obj₃ hT₁ hG₁db (hR _ (hDb _ hG₁db)),
    dbCoh_obj₃ hT₂ (hDb _ (hR _ hG₂db)) hG₂db, fun x ↦
      ⟨(Triangle.isZero₃_iff_isIso₁ _
          ((pull (pullback.fst f₁ x.hom)).map_distinguished _ hT₁)).symm,
        (Triangle.isZero₃_iff_isIso₁ _
          ((pull (pullback.fst f₂ x.hom)).map_distinguished _ hT₂)).symm⟩⟩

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
theorem isOpen_FMLocus_and_isOpen_fmLocus (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (pullback f₁ f₂)) (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    IsOpen (FMLocus f₁ f₂ K) ∧ IsOpen (fmLocus f₁ f₂ K) := by
  have hY₁ := isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  have hKm : DminusCoh _ K := BaseChange.dminusCoh_of_isPseudoCoherent hW hKq hKpc
  have h62 := FourierMukai.BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh _ hY₂ hW
    (isProperHom_snd hf₁) K hKm
  have hqp : IsQuasiPerfect (pullback.snd f₁ f₂) K := h62.1.1 h2
  have hKdb : DbCoh _ K := h62.2 h2
  obtain ⟨G₁, hG₁⟩ := exists_isCompactGeneratorQc Y₁ hY₁.1 hY₁.2.1
  obtain ⟨G₂, hG₂⟩ := exists_isCompactGeneratorQc Y₂ hY₂.1 hY₂.2.1
  -- the fibres, through the unit and counit; of the adjunction `Φ_K ⊣ Φ_{K'}` only this is used
  have key := fun x : Representative S' ↦
    fibre_iff_isIso_pull_unit f₁ f₂ x.hom hS' (isNoetherianSpace_space x) hf₁ hfl₁ hf₂ hfl₂
      (AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1 x) hY₁ hY₂ hW Kq hKpc h2 hqp hKdb
      hG₁ hG₂
  dsimp only at key
  generalize descentAdj f₁ f₂ hY₂ hW hf₁ hf₂ Kq hqp = adj at key
  let e := transformDqcIso f₁ f₂
    (IntegralTransform.isQuasiCompact_of_isProper (isProperHom_snd hf₁))
    (IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_snd hf₁)) Kq
  -- the cones of `η_{G₁}`, `ε_{G₂}`, in `D^b_coh`, and their pullbacks
  obtain ⟨C₁, C₂, hC₁, hC₂, hz⟩ :=
    exists_dbCoh_cones_unit_counit f₁ f₂ hS' hf₁ hf₂ Kq hKpc h1 h2 e adj hG₁ hG₂
  have r := loci_eq_compl_of_cones f₁ f₂ hS' hf₁ hf₂ K hC₁ hC₂
    (fun x ↦ (key x).1.trans (hz x).1)
    (fun x ↦ (key x).2.trans (and_congr (hz x).1 (hz x).2))
  exact ⟨r.2.2.1, r.2.2.2⟩

end Theorem

end FourierMukai.Openness
