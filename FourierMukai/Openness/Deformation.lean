/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Points.Residual
public import FourierMukai.IntegralTransform.MonoKernel
public import FourierMukai.Openness.CubeComposition
public import FourierMukai.Openness.RepresentativeIndependence
public import FourierMukai.Statements.Notions

/-!
# GL26 Corollary 12.4: the loci `fm`, `FM` commute with base change

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12.1
(`sec:loci_rel_perf`), over algebraic spaces.

**Corollary 12.4** (`cor:deform`): in Setup 2.20 (`setup:fm_cube_pullback`), let
`K ∈ D_qc(Y₁ ×_S Y₂)` be pseudocoherent and relatively perfect over each `Y_i`.  Then
`t⁻¹(fm(K)) = fm(L(t')^*K)` and `t⁻¹(FM(K)) = FM(L(t')^*K)`.

## Main results

* `preimage_fmLocus_eq_and_preimage_FMLocus_eq`: **Corollary 12.4**, from Lemma 12.2
  (`Openness.fFOrEquivOn_fibreTransform_iff_of_point_eq`).
* `fmLocus_baseChangeKernel_subset`, `FMLocus_baseChangeKernel_subset`:
  `fm(L(t')^*K) ⊆ t⁻¹(fm(K))`, `FM(L(t')^*K) ⊆ t⁻¹(FM(K))` for every `K` and every `t`, with no
  hypothesis.
* `mem_locus_baseChangeKernel_iff`: for a representative `z : Spec k ⟶ T`, the fibre transform of
  `L(t')^*K` at `z` is fully faithful (an equivalence) on `D_qc` iff that of `K` at
  `t ∘ z : Spec k ⟶ S'` is.

## Implementation notes

### Proof

A representative `z : Spec k ⟶ T` of `q` gives the representative `t ∘ z` of `t(q)`
(`AlgebraicSpace.ofHom`), and the fibre transform of `L(t')^*K` at `z` is identified with that of
`K` at `t ∘ z` (`fFOrEquivOn_dqc_fibreTransform_comp_iff`; GL26: "pseudofunctoriality").  So
`q ∈ fm(L(t')^*K)` implies `t(q) ∈ fm(K)`; conversely, if `t(q) ∈ fm(K)` then full faithfulness
holds at the representative `t ∘ z` of `t(q)` by Lemma 12.2, hence `q ∈ fm(L(t')^*K)`.

### Non-vacuity

`FourierMukaiExamples/Openness/FibreTransform.lean`.

## References

* [GL26] Corollary 12.4, Lemma 2.8.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Openness

open FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries
  FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The composite of a representative `z : Spec k ⟶ T` with `t : T ⟶ S'` represents `t([z])`
(GL26 Lemma 2.8, `lem:factor_residual_gerbes`). -/
theorem point_ofHom_comp {T S' : AlgebraicSpaces B S hS} (z : Representative T) (t : T ⟶ S') :
    (AlgebraicSpace.ofHom (z.hom ≫ t)).point = ptsMap t z.point := by
  have h := AlgebraicSpace.ptsMap_tautological (z.hom ≫ t)
  have h' : ptsMap (z.hom ≫ t) (AlgebraicSpace.tautological hS z.contained z.toBase).point =
      ptsMap t (ptsMap z.hom (AlgebraicSpace.tautological hS z.contained z.toBase).point) := by
    simp only [ptsMap, ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp,
      Function.comp_apply]
  have h₂ : ptsMap z.hom (AlgebraicSpace.tautological hS z.contained z.toBase).point = z.point :=
    (AlgebraicSpace.ptsMap_tautological z.hom).trans
      (congrArg (fun r : Representative T ↦ r.point) (AlgebraicSpace.ofHom_hom z))
  exact h.symm.trans (h'.trans (congrArg (ptsMap t) h₂))

section Corollary

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
  (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **The fibre of `L(t')^*K` at `z` is the fibre of `K` at `t ∘ z`**: for a representative
`z : Spec k ⟶ T`, the fibre transform of `L(t')^*K` at `z` is fully faithful (resp. an
equivalence) on `D_qc` iff the fibre transform of `K` at the representative `t ∘ z` of `t([z])`
is. -/
theorem mem_locus_baseChangeKernel_iff (equiv : Bool) (K : D B S hS (pullback f₁ f₂))
    (z : Representative T) :
    FFOrEquivOn equiv (Dqc _) (Dqc _)
        (IntegralTransform.fibreTransform (pullback.snd f₁ t) (pullback.snd f₂ t) z.hom
          (IntegralTransform.baseChangeKernel f₁ f₂ t K)) ↔
      FFOrEquivOn equiv (Dqc _) (Dqc _)
        (IntegralTransform.fibreTransform f₁ f₂ (AlgebraicSpace.ofHom (z.hom ≫ t)).hom K) :=
  (fFOrEquivOn_dqc_fibreTransform_comp_iff f₁ f₂ t z.hom equiv K).trans
    (fFOrEquivOn_fibreTransform_congr f₁ f₂ (AlgebraicSpace.hom_ofHom (z.hom ≫ t)).symm equiv
      (fun X ↦ Dqc X) K)

variable {f₁ f₂} in
/-- For isomorphic kernels `K ≅ K'`, a fibre of `Φ_{K'}` is fully faithful (resp. an equivalence) on
`D_qc` if that of `Φ_K` is. -/
theorem fFOrEquivOn_fibreTransform_of_iso (equiv : Bool) {K K' : D B S hS (pullback f₁ f₂)}
    (e : K ≅ K')
    (h : FFOrEquivOn equiv (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t K)) :
    FFOrEquivOn equiv (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t K') :=
  have : (Dqc (pullback f₂ t)).IsClosedUnderIsomorphisms :=
    AlgebraicSpace.isClosedUnderIsomorphisms_dqc _
  fFOrEquivOn_of_iso equiv
    (transformOverMapIso _ _ ((pull (cubeMap f₁ f₂ t)).mapIso e.symm)) h

/-- Isomorphic kernels have the same locus `fm`. -/
theorem fmLocus_eq_of_iso {K K' : D B S hS (pullback f₁ f₂)} (e : K ≅ K') :
    fmLocus f₁ f₂ K = fmLocus f₁ f₂ K' :=
  Set.ext fun _ ↦ exists_congr fun x ↦ and_congr_right fun _ ↦
    ⟨fFOrEquivOn_fibreTransform_of_iso x.hom false e,
      fFOrEquivOn_fibreTransform_of_iso x.hom false e.symm⟩

/-- Isomorphic kernels have the same locus `FM`. -/
theorem FMLocus_eq_of_iso {K K' : D B S hS (pullback f₁ f₂)} (e : K ≅ K') :
    FMLocus f₁ f₂ K = FMLocus f₁ f₂ K' :=
  Set.ext fun _ ↦ exists_congr fun x ↦ and_congr_right fun _ ↦
    ⟨fFOrEquivOn_fibreTransform_of_iso x.hom true e,
      fFOrEquivOn_fibreTransform_of_iso x.hom true e.symm⟩

/-- `fm(L(t')^*K) ⊆ t⁻¹(fm(K))`, for every kernel `K` and every `t : T ⟶ S'`. -/
theorem fmLocus_baseChangeKernel_subset (K : D B S hS (pullback f₁ f₂)) :
    fmLocus (pullback.snd f₁ t) (pullback.snd f₂ t) (IntegralTransform.baseChangeKernel f₁ f₂ t K) ⊆
      ptsMap t ⁻¹' fmLocus f₁ f₂ K := by
  rintro q ⟨z, rfl, hz⟩
  exact ⟨AlgebraicSpace.ofHom (z.hom ≫ t), point_ofHom_comp z t,
    (mem_locus_baseChangeKernel_iff f₁ f₂ t false K z).1 hz⟩

/-- `FM(L(t')^*K) ⊆ t⁻¹(FM(K))`, for every kernel `K` and every `t : T ⟶ S'`. -/
theorem FMLocus_baseChangeKernel_subset (K : D B S hS (pullback f₁ f₂)) :
    FMLocus (pullback.snd f₁ t) (pullback.snd f₂ t) (IntegralTransform.baseChangeKernel f₁ f₂ t K) ⊆
      ptsMap t ⁻¹' FMLocus f₁ f₂ K := by
  rintro q ⟨z, rfl, hz⟩
  exact ⟨AlgebraicSpace.ofHom (z.hom ≫ t), point_ofHom_comp z t,
    (mem_locus_baseChangeKernel_iff f₁ f₂ t true K z).1 hz⟩

end Corollary

/-- **Corollary 12.4** (`cor:deform`).  Let `S'` be a Noetherian algebraic space,
`f_i : Y_i ⟶ S'` proper flat morphisms of algebraic spaces and `t : T ⟶ S'` a morphism of algebraic
spaces, with induced `t'`.  Let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudocoherent and relatively perfect
over each `Y_i`.  Then `|t|⁻¹(fm(K)) = fm(L(t')^*K)` and `|t|⁻¹(FM(K)) = FM(L(t')^*K)`, the loci of
`L(t')^*K` being taken for `Y_i ×_{S'} T ⟶ T`.  From Lemma 12.2
(`fFOrEquivOn_fibreTransform_iff_of_point_eq`).

Source statement: "Let $S$ be a Noetherian algebraic space, $f_1\colon Y_1 \to S$ and
$f_2\colon Y_2 \to S$ be proper flat morphisms of algebraic spaces.  Suppose $t\colon T \to S$ is a
morphism of algebraic spaces with induced morphism
$t^\prime\colon Y_1\times_S Y_2\times_S T \to Y_1\times_S Y_2$.  Choose
$K\in D_{qc}(Y_1 \times_{S} Y_2)$ pseudocoherent and relatively perfect over each $Y_i$.  Then
$t^{-1}(\operatorname{fm}(K)) = \operatorname{fm}(\mathbf{L}(t^\prime)^\ast K)$ and
$t^{-1}(\operatorname{FM}(K)) = \operatorname{FM}(\mathbf{L}(t^\prime)^\ast K)$." -/
@[paper GL26 "cor:deform"]
theorem preimage_fmLocus_eq_and_preimage_FMLocus_eq
    {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (pullback f₁ f₂)) (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    ptsMap t ⁻¹' fmLocus f₁ f₂ K =
        fmLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
          (IntegralTransform.baseChangeKernel f₁ f₂ t K) ∧
      ptsMap t ⁻¹' FMLocus f₁ f₂ K =
        FMLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
          (IntegralTransform.baseChangeKernel f₁ f₂ t K) := by
  have key : ∀ (equiv : Bool) (q : Pts T),
      (∃ x : Representative S', x.Represents (ptsMap t q) ∧
        FFOrEquivOn equiv (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)) →
      ∃ z : Representative T, z.Represents q ∧
        FFOrEquivOn equiv (Dqc _) (Dqc _)
          (IntegralTransform.fibreTransform (pullback.snd f₁ t) (pullback.snd f₂ t) z.hom
            (IntegralTransform.baseChangeKernel f₁ f₂ t K)) := by
    rintro equiv q ⟨x, hx, hxK⟩
    obtain ⟨z, hz⟩ : ∃ z : Representative T, z.Represents q := Quot.exists_rep q
    refine ⟨z, hz, (mem_locus_baseChangeKernel_iff f₁ f₂ t equiv K z).2 ?_⟩
    exact (fFOrEquivOn_fibreTransform_iff_of_point_eq f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc h1
      h2 equiv x
      (AlgebraicSpace.ofHom (z.hom ≫ t))
      (hx.trans ((congrArg (ptsMap t) hz).symm.trans (point_ofHom_comp z t).symm))).1 hxK
  exact ⟨Set.Subset.antisymm (fun q hq ↦ key false q hq)
      (fmLocus_baseChangeKernel_subset f₁ f₂ t K),
    Set.Subset.antisymm (fun q hq ↦ key true q hq)
      (FMLocus_baseChangeKernel_subset f₁ f₂ t K)⟩

end FourierMukai.Openness
