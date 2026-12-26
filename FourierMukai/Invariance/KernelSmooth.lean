/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Invariance.PerfectKernel
import FourierMukai.Perfectness.Fibres
import StacksFrontier.AlgebraicGeometry.Spaces.PrimeResidueFieldSite
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty

/-!
# Smooth Fourier–Mukai partners have perfect kernels

Let `f₁ : Y₁ ⟶ S'` and `f₂ : Y₂ ⟶ S'` be proper flat morphisms of Noetherian algebraic spaces, and
let `E ∈ Dᵇ_coh(Y₁ ×_{S'} Y₂)` define an equivalence.  Then `f₁` is smooth if and only if `f₂` is
smooth, if and only if `E` is perfect.

## Main results

* `FourierMukai.Invariance.isSmoothHom_iff_perf`: `f₁` is smooth if and only if `E` is perfect
  (`prop:kernel_smoothness`).
* `FourierMukai.Invariance.isSmoothHom_tfae_perf`: the three conditions are equivalent
  (`thm:smoothness`).

## References

* [GL26b, Theorem 1.1 and Proposition 5.10]
* [GL26, Corollary 6.18 and Theorem 10.13]
* [Stacks Project](https://stacks.math.columbia.edu), Tags 038V, 038X, 03ZF and 09TF.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries

namespace FourierMukai.Invariance

open FourierMukai.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- Every point `p` of a quasi-separated algebraic space has a representative `Spec k ⟶ X` with `k`
algebraically closed: an algebraic closure of the residue field of `p`. -/
theorem exists_isAlgClosed_representative (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hX : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (p : Pts X) :
    ∃ x : Representative X, x.Represents p ∧ IsAlgClosed x.carrier := by
  let x := Openness.residueRepresentative hZ hX p
  have hx := Openness.residueRepresentative_represents hZ hX p
  let K := AlgebraicClosure x.carrier
  have hK : B.Contains (Spec (.of K)) := B.contains_spec_algebraicClosure x.contained
  let a : Spec (.of K) ⟶ Spec (.of x.carrier) :=
    Spec.map (CommRingCat.ofHom (algebraMap x.carrier K))
  let t : AlgebraicSpace.fieldSpace hS hK (a ≫ x.toBase) ⟶ x.space :=
    ObjectProperty.homMk (yoneda.map (Over.homMk ⟨a⟩ rfl :
      AlgebraicSpace.fieldObject hS hK (a ≫ x.toBase) ⟶ x.siteObject B S hS X.1))
  let y := (AlgebraicSpace.tautological hS hK (a ≫ x.toBase)).point
  have hy : ptsMap x.hom (ptsMap t y) ∈ Set.range (ptsMap x.hom) := ⟨_, rfl⟩
  rw [AlgebraicSpace.range_ptsMap, AlgebraicSpace.ofHom_hom] at hy
  exact ⟨AlgebraicSpace.ofHom (t ≫ x.hom), AlgebraicSpace.ofHom_represents_of_mem_range _
    ⟨y, (congrFun (pointsMap_comp B S hS _ _ _) y).trans (hy.trans hx)⟩,
    inferInstanceAs (IsAlgClosed (AlgebraicClosure _))⟩

/-- Let `f₁`, `f₂` be proper and flat over a Noetherian `S'`, and let `E ∈ Dᵇ_coh(Y₁ ×_{S'} Y₂)`
define an equivalence.  If `f₁` is smooth, then `E` is perfect: the fibres of `Y₁ ×_{S'} Y₂` over
`S'` are smooth, hence regular, so the restriction of `E` to each of them is perfect. -/
theorem perf_of_isSmoothHom {hZ : B.Contains (⊤_ Scheme.{u})}
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (h : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E)) (hsm : IsSmoothHom f₁) :
    Perf _ E := by
  have hsm₂ := isSmoothHom_of_isFourierMukaiKernel hS' hf₁ hfl₁ hf₂ hfl₂ ⟨hE, h⟩ hsm
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hW := BaseChange.isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ f₂) hY₂
    (BaseChange.isProperHom_snd hf₁)
  have hπ : IsProperHom (pullback.snd f₁ f₂ ≫ f₂) :=
    isProper_comp B S hS (pullback f₁ f₂).2 Y₂.2 S'.2 _ _ (BaseChange.isProperHom_snd hf₁) hf₂
  refine Perfectness.perf_of_forall_perf_pull_fibre hW (pullback.snd f₁ f₂ ≫ f₂)
    (isFinitePresentation_of_isFiniteType B S hS (pullback f₁ f₂).2 S'.2 _ hS'.2.2 hπ.2.1
      (IntegralTransform.isQuasiSeparated_of_isProper hπ)) hE fun p ↦ ?_
  let x := Openness.residueRepresentative hZ hS'.2.1 p
  refine ⟨x, Openness.residueRepresentative_represents hZ hS'.2.1 p, ?_⟩
  have hT := BaseChange.isNoetherianSpace_space hZ x
  -- the fibre is smooth over the field, hence regular
  let q := pullback.snd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
  have hq : IsSmoothHom (q ≫ pullback.snd f₂ x.hom) :=
    isSmooth_comp B S hS (pullback (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)).2
      (pullback f₂ x.hom).2 x.space.2 _ _
      (AlgebraicSpace.isSmoothHom_pullback_snd _ _ (AlgebraicSpace.isSmoothHom_pullback_snd f₁ x.hom
        hsm))
      (AlgebraicSpace.isSmoothHom_pullback_snd f₂ x.hom hsm₂)
  have hreg := AlgebraicSpace.isRegularSpace_of_isSmoothHom _ hq
  have hF := BaseChange.isNoetherianSpace_of_isProperHom hZ q
    (BaseChange.isNoetherianSpace_of_isProperHom hZ (pullback.snd f₂ x.hom) hT
      (BaseChange.isProperHom_snd hf₂))
        (BaseChange.isProperHom_snd (BaseChange.isProperHom_snd hf₁))
  have hperf : Perf _ (IntegralTransform.baseChangeKernel f₁ f₂ x.hom E) :=
    (Perfectness.dbCoh_le_perf_of_isRegularSpace hF.1 hreg) _
      (isRelPerfOver_and_dbCoh_baseChangeKernel hS' hf₁ hfl₁ hf₂ hfl₂ hE h hT x.hom).2
  -- the fibre of `Y₁ ×_{S'} Y₂` is the fibre product of the fibres
  have sq := (BaseChange.isPullback_cubeMap_snd f₁ f₂ x.hom).paste_vert
    (IsPullback.of_hasPullback f₂ x.hom)
  have he : sq.isoPullback.inv ≫ cubeMap f₁ f₂ x.hom =
      pullback.fst (pullback.snd f₁ f₂ ≫ f₂) x.hom := sq.isoPullback_inv_fst
  rw [← he]
  exact RingedSite.IsPerfect.of_iso _ (Perfectness.perf_pull sq.isoPullback.inv hperf)
    ((BaseChange.pullComp B S hS sq.isoPullback.inv (cubeMap f₁ f₂ x.hom)).app E).symm

/-- Let `f₁`, `f₂` be proper and flat over a Noetherian `S'`, and let `E ∈ Dᵇ_coh(Y₁ ×_{S'} Y₂)`
define an equivalence.  If `E` is perfect, then `f₁` is smooth: for every point of `S'` and an
algebraic closure `k` of its residue field, `Y₁ ×_{S'} Spec k` is regular
([GL26b, Lemma 5.8]), hence smooth over `k`. -/
theorem isSmoothHom_of_perf {hZ : B.Contains (⊤_ Scheme.{u})}
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (h : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E)) (hperf : Perf _ E) :
    IsSmoothHom f₁ := by
  have hfp : IsLocallyOfFinitePresentationHom f₁ :=
    (isFinitePresentation_of_isFiniteType B S hS Y₁.2 S'.2 f₁.hom hS'.2.2 hf₁.2.1
      (IntegralTransform.isQuasiSeparated_of_isProper hf₁)).1
  refine ((AlgebraicSpace.isSmoothHom_tfae f₁ hfp hfl₁).out 1 3).2 fun p ↦ ?_
  obtain ⟨x, hx, _⟩ := exists_isAlgClosed_representative hZ hS'.2.1 p
  refine ⟨x, hx, ?_⟩
  have hT := BaseChange.isNoetherianSpace_space hZ x
  have hk : IsRegularSpace x.space :=
    AlgebraicSpace.isRegularSpace_of_isSmoothHom (𝟙 x.space)
      (isSmooth_of_isEtale B S hS x.space.2 (isEtale_of_isIso B S hS (𝟙 x.space.1)))
  have hreg : IsRegularSpace (pullback f₁ x.hom) :=
    isRegularSpace_of_perf hT hk (BaseChange.isProperHom_snd hf₁)
      (IntegralTransform.isFlatHom_of_isPullback (.of_hasPullback f₁ x.hom) hfl₁)
        (BaseChange.isProperHom_snd hf₂)
      (isRelPerfOver_and_dbCoh_baseChangeKernel hS' hf₁ hfl₁ hf₂ hfl₂ hE h hT x.hom).2
      (isEquivalenceOn_fibreTransform hS' hf₁ hfl₁ hf₂ hfl₂ hE h hT x.hom
        (AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1 x)).2.1
      (Perfectness.perf_pull (cubeMap f₁ f₂ x.hom) hperf)
  exact AlgebraicSpace.isSmoothHom_of_isRegularSpace (k := x.carrier) (pullback.snd f₁ x.hom)
    ((isLocallyOfFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback
      (IsPullback.of_hasPullback f₁ x.hom) hfp) hreg

/-- **Proposition 5.10** (`prop:kernel_smoothness`).  Let `f₁`, `f₂` be proper flat morphisms to a
Noetherian algebraic space `S'` such that `Y₁` and `Y₂` are Fourier–Mukai `S'`-partners given by
`E ∈ Dᵇ_coh(Y₁ ×_{S'} Y₂)`.  Then `f₁` is smooth if and only if `E` is perfect.

Source statement: Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic spaces.
Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $S$-partners given by a kernel
$E\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$.  Then $f_1$ is smooth if, and only if,
$E\in\operatorname{Perf}(Y_1\times_S Y_2)$.

The spaces `Y_i` are Noetherian because they are proper over `S'`. -/
@[paper GL26b "prop:kernel_smoothness"]
theorem isSmoothHom_iff_perf {hZ : B.Contains (⊤_ Scheme.{u})}
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : IsFourierMukaiKernel f₁ f₂ E) : IsSmoothHom f₁ ↔ Perf _ E :=
  ⟨perf_of_isSmoothHom hS' hf₁ hfl₁ hf₂ hfl₂ hE.dbCoh hE.isEquivalenceOn,
    isSmoothHom_of_perf hS' hf₁ hfl₁ hf₂ hfl₂ hE.dbCoh hE.isEquivalenceOn⟩

/-- **Theorem 1.1** (`thm:smoothness`).  Let `f₁`, `f₂` be proper flat morphisms to a Noetherian
algebraic space `S'` such that `Y₁` and `Y₂` are Fourier–Mukai `S'`-partners given by
`E ∈ Dᵇ_coh(Y₁ ×_{S'} Y₂)`.  The following are equivalent: (1) `f₁` is smooth; (2) `f₂` is smooth;
(3) `E` is perfect.

Source statement: Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic spaces.
Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $S$-partners given by a kernel
$E\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$.  Then the following are equivalent: (1) $f_1$ is
smooth (2) $f_2$ is smooth (3) $E\in \operatorname{Perf}(Y_1\times_S Y_2)$.

The spaces `Y_i` are Noetherian because they are proper over `S'`. -/
@[paper GL26b "thm:smoothness"]
theorem isSmoothHom_tfae_perf {hZ : B.Contains (⊤_ Scheme.{u})}
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : IsFourierMukaiKernel f₁ f₂ E) :
    [IsSmoothHom f₁, IsSmoothHom f₂, Perf _ E].TFAE := by
  tfae_have 1 ↔ 2 := isSmoothHom_iff_of_isFourierMukaiKernel hS' hf₁ hfl₁ hf₂ hfl₂ hE
  tfae_have 1 ↔ 3 := isSmoothHom_iff_perf hS' hf₁ hfl₁ hf₂ hfl₂ hE
  tfae_finish

/-- Let `f : Y ⟶ S'` be proper and flat over a Noetherian algebraic space, and not smooth.  An
object `E ∈ Dᵇ_coh(Y ×_{S'} Y)` whose transform `Φ_E` is an autoequivalence of `Dᵇ_coh(Y)` is not
perfect.  For the kernel of the identity functor, the direct image of `𝒪_Y` along the diagonal, see
`IsFourierMukaiKernel.diagKernel`. -/
theorem not_perf_of_not_isSmoothHom {hZ : B.Contains (⊤_ Scheme.{u})} {f : Y₁ ⟶ S'}
    (hS' : IsNoetherianSpace hZ S') (hf : IsProperHom f) (hfl : IsFlatHom f)
    (hsm : ¬ IsSmoothHom f) {E : D B S hS (pullback f f)} (hE : IsFourierMukaiKernel f f E) :
    ¬ Perf _ E :=
  fun hperf ↦ hsm ((isSmoothHom_iff_perf hS' hf hfl hf hfl hE).2 hperf)

end FourierMukai.Invariance
