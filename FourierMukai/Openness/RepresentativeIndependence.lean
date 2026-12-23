/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Openness.CubeComposition
import FourierMukai.Equivalence.DescentFaithfullyFlat
import FourierMukai.BaseChange.BoundedCoherent.BaseChangePseudoCoherent
import FourierMukai.AlgebraicSpace.Points.CommonRepresentative
import FourierMukai.Statements.Notions
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback

/-!
# GL26 Lemma 12.2: full faithfulness at a point does not depend on the representative

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12.1
(`sec:loci_rel_perf`), over algebraic spaces.

**Lemma 12.2** (`lem:independence_for_rep_with_ff_or_eq`): in Setup 2.20
(`setup:fm_cube_pullback`), let `K ∈ D_qc(Y₁ ×_S Y₂)` be pseudocoherent and relatively perfect
over each `Y_i`.  The condition that `Φ_K` is fully faithful (resp. an equivalence) at some
`p ∈ |S|` is independent of the representative of `p`.

## What is proved

* `fFOrEquivOn_fibreTransform_iff_of_point_eq`: **Lemma 12.2**, from Proposition 10.11 (1)
  (`DescentAscent.descent_dbCoh_quasiAffine_faithfullyFlat`, used by name) and Corollary 9.4
  (`Spaces.BaseChangeAdjoints.dbCoh_obj_of_adjunction_transformOver`, used by name,
  only for "an equivalence").
* `fFOrEquivOn_fibreTransform_iff_of_point_eq_fullyFaithful`: the fully faithful case, without
  Corollary 9.4.
* `fFOrEquivOn_fibreTransform_of_point_eq`: the implication for two representatives.

## Proof

Let `t : Spec k ⟶ S`, `h : Spec k' ⟶ S` represent `p`, with `Φ_{L(t')^*K}` fully faithful (an
equivalence) on `D_qc`, and let `b : Spec ℓ ⟶ Spec k`, `a : Spec ℓ ⟶ Spec k'` with
`t ∘ b = h ∘ a`.

1. Ascent along `b` for the family `Y_i ×_S Spec k ⟶ Spec k` and the kernel `L(t')^*K`
   (`DescentAscent.ascent_dqc`, the `D_qc` form of Proposition 10.12, `prop:ascending`).
2. The fibre transform of the base change along `t` and then `b` is identified with that along
   `t ∘ b = h ∘ a`, and with that along `h` and then `a`
   (`fFOrEquivOn_dqc_fibreTransform_comp_iff`).
3. Descent along `a` for the family `Y_i ×_S Spec k' ⟶ Spec k'` and the kernel `L(h')^*K`, which
   is pseudo-coherent and relatively perfect over each factor (Theorem 6.16, (1) ⇒ (2)):
   Lemma 10.9 (`lem:equivalences_induced`) over `Spec ℓ` (`D_qc` ⇒ `D^b_coh`), Proposition 10.11
   (1) (`prop:descent`), and Lemma 10.9 over `Spec k'` (`D^b_coh` ⇒ `D_qc`).

Proposition 10.11 is stated for both cases, so the argument for equivalences is the same as for full
faithfulness; Corollary 9.4 enters through Lemma 10.9 over `Spec ℓ`.

## Premises

`DescentAscent.descent_dbCoh_quasiAffine_faithfullyFlat` (Proposition 10.11 (1)).  GL26
Corollary 9.4 (`Spaces.BaseChangeAdjoints.dbCoh_obj_of_adjunction_transformOver`,
equivalences only), Lemma 3.2 (`Spaces.Conservative.isZero_of_isZero_push_of_isQuasiAffineHom`),
Proposition 3.12 (3) ⇒ (1) (`SpacesVerified.perf_of_tensorPointBounded`) and Lemma 4.4 are used
directly; the tagged AxiomMath inputs of `FourierMukai/Equivalence/AdjointBaseChange.lean` and
`AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine`.

## Non-vacuity

`FourierMukai/Openness/NonVacuity.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Openness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.DescentAscent RelativeFM.Spaces.Points

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Lemma 12.2 -/

section Lemma

variable
  (hZ : B.Contains (⊤_ Scheme.{u}))
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Lemma 12.2, one implication** (`lem:independence_for_rep_with_ff_or_eq`): in Setup 2.20
let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over each `Y_i`, and let
`x`, `y` be representatives of one point of `|S'|`.  If the fibre transform at `x` is fully
faithful (resp. an equivalence) on `D_qc`, so is the fibre transform at `y`.  Corollary 9.4
(`dbCoh_obj_of_adjunction_transformOver`) is used only for "an equivalence". -/
theorem fFOrEquivOn_fibreTransform_of_point_eq (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool)
    (x y : Representative S') (hxy : x.point = y.point)
    (h : FFOrEquivOn equiv (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom K)) :
    FFOrEquivOn equiv (Dqc _) (Dqc _) (fibreTransform f₁ f₂ y.hom K) := by
  obtain ⟨r, a, b, ha, hb⟩ := exists_common_representative x y hxy
  have hx := isNoetherianSpace_space hZ x
  have hy := isNoetherianSpace_space hZ y
  have hr := isNoetherianSpace_space hZ r
  have hyqa := Points.Representative.isQuasiAffineHom_hom hS'.2.1 y
  have hbqa := isQuasiAffineHom_fieldMap hZ b
  -- the families over `Spec k` (at `x`) and `Spec k'` (at `y`)
  have hflx₁ : IsFlatHom (pullback.snd f₁ x.hom) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ x.hom) hfl₁
  have hflx₂ : IsFlatHom (pullback.snd f₂ x.hom) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ x.hom) hfl₂
  have hfly₁ : IsFlatHom (pullback.snd f₁ y.hom) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ y.hom) hfl₁
  have hfly₂ : IsFlatHom (pullback.snd f₂ y.hom) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ y.hom) hfl₂
  -- 1. ascent along `Spec ℓ ⟶ Spec k`
  have h₁ : FFOrEquivOn equiv (Dqc _) (Dqc _)
      (fibreTransform (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom) (fieldMap a)
        (baseChangeKernel f₁ f₂ x.hom K)) := by
    have hasc := ascent_dqc
      hZ (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom) (fieldMap a) hx hr (isProperHom_snd hf₁)
      hflx₁ (isProperHom_snd hf₂) hflx₂ (isQuasiAffineHom_fieldMap hZ a)
      (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (cubeMap
        f₁ f₂ x.hom) K hKq)
    cases equiv
    · exact hasc.1 h
    · exact hasc.2 h
  -- 2. `t ∘ b = h ∘ a`
  have h₂ : FFOrEquivOn equiv (Dqc _) (Dqc _) (fibreTransform f₁ f₂ r.hom K) :=
    (fFOrEquivOn_fibreTransform_congr f₁ f₂ ha equiv (fun X => Dqc X) K).1
      ((fFOrEquivOn_dqc_fibreTransform_comp_iff f₁ f₂ x.hom (fieldMap a) equiv K).1 h₁)
  have h₃ : FFOrEquivOn equiv (Dqc _) (Dqc _)
      (fibreTransform (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom) (fieldMap b)
        (baseChangeKernel f₁ f₂ y.hom K)) :=
    (fFOrEquivOn_dqc_fibreTransform_comp_iff f₁ f₂ y.hom (fieldMap b) equiv K).2
      ((fFOrEquivOn_fibreTransform_congr f₁ f₂ hb equiv (fun X => Dqc X) K).2 h₂)
  -- 3. descent along `Spec ℓ ⟶ Spec k'`: the kernels are relatively perfect
  have hKy₁ := isRelPerfOverFst_baseChangeKernel hZ
    f₁ f₂ y.hom hS' hy hf₁ hf₂ hfl₂ hyqa h1
  have hKy₂ := isRelPerfOverSnd_baseChangeKernel hZ
    f₁ f₂ y.hom hS' hy hf₁ hfl₁ hf₂ hyqa h2
  have hKyq : Dqc _ (baseChangeKernel f₁ f₂ y.hom K) :=
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (cubeMap f₁
    f₂ y.hom) K hKq
  have hKypc : IsPseudoCoherent _ (baseChangeKernel f₁ f₂ y.hom K) :=
    AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback (cubeMap f₁ f₂ y.hom) K
      hKpc
  have hKb₁ := isRelPerfOverFst_baseChangeKernel hZ
    (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom) (fieldMap b) hy hr
    (isProperHom_snd hf₁) (isProperHom_snd hf₂) hfly₂ hbqa hKy₁
  have hKb₂ := isRelPerfOverSnd_baseChangeKernel hZ
    (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom) (fieldMap b) hy hr
    (isProperHom_snd hf₁) hfly₁ (isProperHom_snd hf₂) hbqa hKy₂
  have hYy₁ := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ y.hom) hy
    (isProperHom_snd hf₁)
  have hYy₂ := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₂ y.hom) hy
    (isProperHom_snd hf₂)
  have hYb₁ := isNoetherianSpace_of_isProperHom hZ
    (pullback.snd (pullback.snd f₁ y.hom) (fieldMap b)) hr (isProperHom_snd (isProperHom_snd hf₁))
  have hYb₂ := isNoetherianSpace_of_isProperHom hZ
    (pullback.snd (pullback.snd f₂ y.hom) (fieldMap b)) hr (isProperHom_snd (isProperHom_snd hf₂))
  -- Lemma 10.9 over `Spec ℓ` and over `Spec k'`
  have hLr := tfae_fFOrEquivOn_dqc_dbCoh_perf_core
    hZ (pullback.snd (pullback.snd f₁ y.hom) (fieldMap b))
    (pullback.snd (pullback.snd f₂ y.hom) (fieldMap b)) hr hYb₁ hYb₂
    (isProperHom_snd (isProperHom_snd hf₁)) (isProperHom_snd (isProperHom_snd hf₂))
    (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (cubeMap _
      _ (fieldMap b)) _ hKyq)
        (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback
          (cubeMap _ _ (fieldMap b)) _ hKypc) hKb₁ hKb₂
  have hLy := tfae_fFOrEquivOn_dqc_dbCoh_perf_core
    hZ (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom) hy hYy₁ hYy₂
    (isProperHom_snd hf₁) (isProperHom_snd hf₂) hKyq hKypc hKy₁ hKy₂
  have h₄ : FFOrEquivOn equiv (DbCoh _) (DbCoh _)
      (fibreTransform (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom) (fieldMap b)
        (baseChangeKernel f₁ f₂ y.hom K)) := by
    cases equiv
    · exact (hLr.1.out 1 2).1 h₃
    · exact (hLr.2.2.out 1 2).1 h₃
  have h₅ := DescentAscent.descent_dbCoh_quasiAffine_faithfullyFlat hZ (pullback.snd f₁ y.hom)
    (pullback.snd f₂ y.hom) (fieldMap b) hy hr
    (isProperHom_snd hf₁) hfly₁ (isProperHom_snd hf₂) hfly₂ hbqa (isFlatHom_fieldMap b)
    (isSurjective_fieldMap b) _ hKyq hKypc hKy₁ hKy₂ equiv h₄
  cases equiv
  · exact (hLy.1.out 1 2).2 h₅
  · exact hLy.2.1 h₅

/-- **Lemma 12.2, fully faithful case** (`lem:independence_for_rep_with_ff_or_eq`): in Setup 2.20
let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over each `Y_i`.  For two
representatives `x`, `y` of one point of `|S'|`, the fibre transform at `x` is fully faithful on
`D_qc` iff the fibre transform at `y` is.  From Proposition 10.11 (1)
(`descent_dbCoh_quasiAffine_faithfullyFlat`). -/
theorem fFOrEquivOn_fibreTransform_iff_of_point_eq_fullyFaithful (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K)
    (x y : Representative S') (hxy : x.point = y.point) :
    FullyFaithfulOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom K) ↔
      FullyFaithfulOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ y.hom K) :=
  ⟨fFOrEquivOn_fibreTransform_of_point_eq
      hZ
      f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 false x y hxy,
    fFOrEquivOn_fibreTransform_of_point_eq
      hZ
      f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 false y x
      hxy.symm⟩

end Lemma

section Independence

/-- **Lemma 12.2** (`lem:independence_for_rep_with_ff_or_eq`).  In Setup 2.20, let
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudocoherent and relatively perfect over each `Y_i`.  Whether `Φ_K`
is fully faithful (resp. an equivalence) at `p ∈ |S'|` does not depend on the representative: for
two representatives `x`, `y` of the same point, `Φ_{L(t_x')^*K}` is fully faithful (resp. an
equivalence) on `D_qc` iff `Φ_{L(t_y')^*K}` is.  From Proposition 10.11 (1)
(`descent_dbCoh_quasiAffine_faithfullyFlat`) and Corollary 9.4
(`dbCoh_obj_of_adjunction_transformOver`, only for "an equivalence"), both used by name.

Source statement: "Consider \Cref{setup:fm_cube_pullback}.  Let
$K\in D_{qc}(Y_1 \times_{S} Y_2)$ be pseudocoherent and relatively perfect over each $Y_i$.  The
condition that $\Phi_K$ is fully faithful (resp. an equivalence) at some $p\in |S|$ is independent
of the representative of $p$." -/
@[paper GL26 "lem:independence_for_rep_with_ff_or_eq"]
theorem fFOrEquivOn_fibreTransform_iff_of_point_eq (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (pullback f₁ f₂)) (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K)
    (equiv : Bool) (x y : Representative S') (hxy : x.point = y.point) :
    FFOrEquivOn equiv (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom K) ↔
      FFOrEquivOn equiv (Dqc _) (Dqc _) (fibreTransform f₁ f₂ y.hom K) :=
  ⟨fFOrEquivOn_fibreTransform_of_point_eq hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 equiv x y
      hxy,
    fFOrEquivOn_fibreTransform_of_point_eq hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 equiv y x
      hxy.symm⟩

end Independence

end RelativeFM.Spaces.Openness
