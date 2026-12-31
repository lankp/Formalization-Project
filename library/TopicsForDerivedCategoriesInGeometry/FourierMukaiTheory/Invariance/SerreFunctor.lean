/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.AdjointKernel
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.ProperProjections
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Induced
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.PartnersEquivalence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.RelativelyPerfectFree
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.SerreFunctorTransfer
public import TriangulatedCategories.Basic

/-!
# Relative Serre functors of Fourier–Mukai partners

Let `f₁ : Y₁ ⟶ S'` and `f₂ : Y₂ ⟶ S'` be proper morphisms to a Noetherian algebraic space, and let
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)` be a kernel whose integral transform `Φ_K` is an equivalence
`D^b_coh(Y₁) ≌ D^b_coh(Y₂)`.  Then `Rf₁_* R𝓗om(P, Q) ≅ Rf₂_* R𝓗om(Φ_K(P), Φ_K(Q))` for perfect `P`
and `Q`, and `Φ_K` carries `f₁`-Serre functors to `f₂`-Serre functors.

## Main definitions

* `DCAG.Invariance.pushSheafHomTransformIso`,
  `DCAG.Invariance.dualPushSheafHomTransformIso`: the isomorphisms of [GL26b,
  Lemma 4.5] (`lem:Gorenstein_alt_proof1`).
* `DCAG.Invariance.rightAdjointPerfTransform`: the integral transform
  `Perf(Y₂) ⥤ Perf(Y₁)` with kernel `𝐑𝓗om(K, p₂^! 𝒪_{Y₂})`.
* `DCAG.Invariance.pushSheafHomSerreTransformIso`: the isomorphism of [GL26b,
  Lemma 4.6] (`lem:Gorenstein_alt_proof2`).
* `DCAG.Invariance.partnersSerreFunctor`: the `f₂`-Serre functor
  `Φ_K ∘ 𝕊₁ ∘ Φ_{𝐑𝓗om(K, p₂^! 𝒪_{Y₂})}` of an `f₁`-Serre functor `𝕊₁`.

## References

* [GL26b, Lemmas 4.5 and 4.6]
* [GL26, Remark 2.7, Proposition 9.3 and Lemma 10.9]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.RelativelyPerfect

universe u

namespace DCAG.Invariance

open DCAG.IntegralTransform

open DCAG.Duality

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

section PerfTransform

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ Z) (f₂ : Y₂ ⟶ Z)
  {K : D B S hS (pullback f₁ f₂)} (hperf : ∀ P, Perf Y₁ P → Perf Y₂ ((transformOver f₁ f₂ K).obj P))

/-- `Φ_K` on perfect objects is the restriction of `Φ_K`. -/
theorem perfTransform_eq : perfTransform f₁ f₂ hperf =
    (Perf Y₂).lift ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K) fun P ↦ hperf P.obj P.property :=
  rfl

/-- `Φ_K` on perfect objects, followed by the inclusion of `Perf(Y₂)` in `D(𝒪_{Y₂})`. -/
def perfTransformCompιIso :
    perfTransform f₁ f₂ hperf ⋙ (Perf Y₂).ι ≅ (Perf Y₁).ι ⋙ transformOver f₁ f₂ K :=
  (Perf Y₂).liftCompιIso _ _

/-- The functor `perfTransform` is an equivalence if and only if `Φ_K` restricts to an equivalence
on perfect objects. -/
theorem isEquivalence_perfTransform_iff : (perfTransform f₁ f₂ hperf).IsEquivalence ↔
    IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K) := by
  rw [perfTransform_eq]
  exact ⟨fun h ↦ isEquivalenceOn_iff_exists.2 ⟨hperf, h⟩,
    fun h ↦ (isEquivalenceOn_iff_exists.1 h).choose_spec⟩

end PerfTransform

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- If `Φ_K` restricts to an equivalence `D^b_coh(Y₁) ≌ D^b_coh(Y₂)`, for `f₁` and `f₂` proper over
a Noetherian `S'` and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`, then it is an equivalence on `D_qc` and on
`Perf` ([GL26, Remark 2.7 and Lemma 10.9]). -/
theorem isEquivalenceOn_dqc_and_perf (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K)
    (h : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) :
    (IsRelPerfOverFst f₁ f₂ K ∧ IsRelPerfOverSnd f₁ f₂ K) ∧
      IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K) ∧
        IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K) := by
  have hY₁ := BaseChange.isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  obtain ⟨h₁, h₂⟩ := isRelPerfOver_of_isEquivalenceOn_dbCoh hS' hf₁ hf₂ hK h
  have htfae := Equivalence.tfae_fFOrEquivOn_dqc_dbCoh_perf f₁ f₂ hS' hY₁ hY₂ hf₁ hf₂ K hK
    h₁ h₂ true
  simp only [fFOrEquivOn_true] at htfae
  exact ⟨⟨h₁, h₂⟩, (htfae.out 1 2).2 h, (htfae.out 2 3).1 h⟩

variable {f₁ f₂}
variable (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
  {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K)
  (h : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K))

/-- **Lemma 4.5 (1)** (`lem:Gorenstein_alt_proof1`).  Let `f_i : Y_i ⟶ S'` be proper morphisms to a
Noetherian algebraic space and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)` a kernel (`B` in the source) such that
`Φ_K` restricts to an equivalence `D^b_coh(Y₁) ≌ D^b_coh(Y₂)`.  Then
`Rf₁_* R𝓗om(P, Q) ≅ Rf₂_* R𝓗om(Φ_K(P), Φ_K(Q))`, naturally in `P, Q ∈ Perf(Y₁)`.

Source statement: Let $f_i\colon Y_i \to S$ be proper flat morphisms of Noetherian algebraic
spaces.  Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $S$-partners given by
$B\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$.  There are natural isomorphisms for all
$P,Q\in \operatorname{Perf}(Y_1)$: (1) $\mathbf{R}(f_1)_\ast
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (P,Q) \cong \mathbf{R}(f_2)_\ast
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (\Phi_B (P), \Phi_B (Q))$ [(2) is
`dualPushSheafHomTransformIso`].

The internal Hom is that of `D(𝒪)`, which agrees with that of `D_qc` for perfect `P`.  Flatness of
the `f_i` is not needed, and the `Y_i` are Noetherian because they are proper over `S'`. -/
@[paper GL26b "lem:Gorenstein_alt_proof1" "(1)"]
def pushSheafHomTransformIso :
    (Perf Y₁).ι.op ⋙ pushSheafHom f₁ ⋙ (Functor.whiskeringLeft _ _ _).obj (Perf Y₁).ι ≅
      ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K).op ⋙ pushSheafHom f₂ ⋙
        (Functor.whiskeringLeft _ _ _).obj ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K) :=
  have hE := (isEquivalenceOn_dqc_and_perf f₁ f₂ hS' hf₁ hf₂ hK h).2
  pushSheafHomIso f₁ f₂ hK.dqc (IntegralTransform.isQuasiCompact_of_isProper
    (BaseChange.isProperHom_snd hf₁))
    (IntegralTransform.isQuasiSeparated_of_isProper (BaseChange.isProperHom_snd hf₁))
      hE.1.fullyFaithfulOn
    (IntegralTransform.isQuasiCompact_of_isProper hf₁)
      (IntegralTransform.isQuasiSeparated_of_isProper hf₁)
    (IntegralTransform.isQuasiCompact_of_isProper hf₂)
      (IntegralTransform.isQuasiSeparated_of_isProper hf₂) hE.2.prop_obj

/-- **Lemma 4.5 (2)** (`lem:Gorenstein_alt_proof1`).  In the situation of
`pushSheafHomTransformIso`, there is an isomorphism
`R𝓗om(Rf₁_* R𝓗om(P, Q), 𝒪_{S'}) ≅ R𝓗om(Rf₂_* R𝓗om(Φ_K(P), Φ_K(Q)), 𝒪_{S'})`, natural in
`P, Q ∈ Perf(Y₁)`.

Source statement: Let $f_i\colon Y_i \to S$ be proper flat morphisms of Noetherian algebraic spaces.
Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $S$-partners given by $B\in
D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$. [...] (2) $\operatorname{\mathbf{R}\mathcal{H}\!
\mathit{om}} ( \mathbf{R}(f_1)_\ast \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (P,Q)
,\mathcal{O}_S) \cong \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (\mathbf{R}(f_2)_\ast
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (\Phi_B (P), \Phi_B (Q)), \mathcal{O}_S)$. -/
@[paper GL26b "lem:Gorenstein_alt_proof1" "(2)"]
def dualPushSheafHomTransformIso :
    (Perf Y₁).ι.op ⋙ dualPushSheafHom f₁ ⋙ (Functor.whiskeringLeft _ _ _).obj (Perf Y₁).ι ≅
      ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K).op ⋙ dualPushSheafHom f₂ ⋙
        (Functor.whiskeringLeft _ _ _).obj ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K) :=
  have hE := (isEquivalenceOn_dqc_and_perf f₁ f₂ hS' hf₁ hf₂ hK h).2
  dualPushSheafHomIso f₁ f₂ hK.dqc
    (IntegralTransform.isQuasiCompact_of_isProper (BaseChange.isProperHom_snd hf₁))
    (IntegralTransform.isQuasiSeparated_of_isProper (BaseChange.isProperHom_snd hf₁))
      hE.1.fullyFaithfulOn
    (IntegralTransform.isQuasiCompact_of_isProper hf₁)
      (IntegralTransform.isQuasiSeparated_of_isProper hf₁)
    (IntegralTransform.isQuasiCompact_of_isProper hf₂)
      (IntegralTransform.isQuasiSeparated_of_isProper hf₂) hE.2.prop_obj

section RightAdjoint

variable {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)

/-- `Φ_K` as a functor `D_qc(Y₁) ⥤ D_qc(Y₂)`. -/
def dqcTransform (hΦ : ∀ E, Dqc Y₁ E → Dqc Y₂ ((transformOver f₁ f₂ K).obj E)) :
    (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory :=
  (Dqc Y₂).lift ((Dqc Y₁).ι ⋙ transformOver f₁ f₂ K) fun E ↦ hΦ E.obj E.property

/-- The integral transform `D_qc(Y₂) ⥤ D_qc(Y₁)` with kernel `𝐑𝓗om(K, p₂^! 𝒪_{Y₂})`. -/
def rightAdjointDqcTransform :
    (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory :=
  (Dqc Y₁).lift ((Dqc Y₂).ι ⋙ spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
      (BaseChange.rightAdjointKernel f₁ f₂
        (BaseChange.isQcqsHom_snd_of_isProperHom f₁ f₂ hS' hf₁ hf₂) adjZ
        ⟨K, hK.dqc⟩).obj) fun E ↦
    Openness.AreFourierMukaiPartners.dqc_spanTransform_snd_fst hf₂
      (BaseChange.rightAdjointKernel f₁ f₂
        (BaseChange.isQcqsHom_snd_of_isProperHom f₁ f₂ hS' hf₁ hf₂) adjZ
        ⟨K, hK.dqc⟩).property E.obj E.property

include hS' hf₁ h in
/-- `Φ_{𝐑𝓗om(K, p₂^! 𝒪_{Y₂})} ∘ Φ_K ≅ 𝟭` on `D_qc(Y₁)`: the two transforms are adjoint
([GL26, Proposition 9.3]) and `Φ_K` is an equivalence. -/
theorem nonempty_dqcTransform_comp_rightAdjoint_iso
    (hΦ : ∀ E, Dqc Y₁ E → Dqc Y₂ ((transformOver f₁ f₂ K).obj E)) :
    Nonempty (dqcTransform hΦ ⋙ rightAdjointDqcTransform hS' hf₁ hf₂ hK adjZ ≅ 𝟭 _) := by
  obtain ⟨hr, hq, -⟩ := isEquivalenceOn_dqc_and_perf f₁ f₂ hS' hf₁ hf₂ hK h
  obtain ⟨_, hF⟩ := isEquivalenceOn_iff_exists.1 hq
  have : (dqcTransform hΦ).IsEquivalence := hF
  obtain ⟨adj⟩ := (BaseChange.exists_adjunction_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂
    ⟨K, hK.dqc⟩ hK.isPseudoCoherent hr.2
    (BaseChange.isQcqsHom_snd_of_isProperHom f₁ f₂ hS' hf₁ hf₂) adjZ).1 (dqcTransform hΦ)
    (rightAdjointDqcTransform hS' hf₁ hf₂ hK adjZ)
    ((Dqc Y₂).liftCompιIso _ _) ((Dqc Y₁).liftCompιIso _ _)
  exact ⟨(asIso adj.unit).symm⟩

include hS' hf₁ hf₂ h in
/-- The integral transform with kernel `𝐑𝓗om(K, p₂^! 𝒪_{Y₂})` preserves perfect objects: it is
quasi-inverse to `Φ_K`, which restricts to an equivalence on perfect objects. -/
theorem perf_rightAdjointDqcTransform (P : D B S hS Y₂) (hP : Perf Y₂ P) :
    Perf Y₁ ((spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
      (BaseChange.rightAdjointKernel f₁ f₂
        (BaseChange.isQcqsHom_snd_of_isProperHom f₁ f₂ hS' hf₁ hf₂) adjZ
        ⟨K, hK.dqc⟩).obj).obj P) := by
  obtain ⟨-, hq, hP₂⟩ := isEquivalenceOn_dqc_and_perf f₁ f₂ hS' hf₁ hf₂ hK h
  obtain ⟨e⟩ := nonempty_dqcTransform_comp_rightAdjoint_iso hS' hf₁ hf₂ hK h adjZ hq.prop_obj
  obtain ⟨hpf, -⟩ := isEquivalenceOn_iff_exists.1 hP₂
  have := (isEquivalence_perfTransform_iff f₁ f₂ hpf).2 hP₂
  let P₁ := (perfTransform f₁ f₂ hpf).objPreimage ⟨P, hP⟩
  let i := (Perf Y₂).ι.mapIso ((perfTransform f₁ f₂ hpf).objObjPreimageIso ⟨P, hP⟩)
  exact RingedSite.IsPerfect.of_iso _ P₁.property
    ((((Dqc Y₁).ι.mapIso (e.app ⟨P₁.obj,
      qcohDerived_of_isPerfect_derivedCategoryB Y₁ _ P₁.property⟩)).symm) ≪≫
      (spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) _).mapIso
        ((perfTransformCompιIso f₁ f₂ hpf).symm.app P₁ ≪≫ i))

/-- The integral transform `Perf(Y₂) ⥤ Perf(Y₁)` with kernel `𝐑𝓗om(K, p₂^! 𝒪_{Y₂})`, for a kernel
`K` whose integral transform is an equivalence.  The kernel is the library's
`BaseChange.rightAdjointKernel`, with `p₂^× ≅ p₂^!` ([GL26, Lemma 2.22]). -/
def rightAdjointPerfTransform : (Perf Y₂).FullSubcategory ⥤ (Perf Y₁).FullSubcategory :=
  (Perf Y₁).lift ((Perf Y₂).ι ⋙ spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
      (BaseChange.rightAdjointKernel f₁ f₂
        (BaseChange.isQcqsHom_snd_of_isProperHom f₁ f₂ hS' hf₁ hf₂) adjZ
        ⟨K, hK.dqc⟩).obj) fun P ↦
    perf_rightAdjointDqcTransform hS' hf₁ hf₂ hK h adjZ P.obj P.property

/-- `rightAdjointPerfTransform` is a quasi-inverse of `Φ_K` on perfect objects. -/
theorem nonempty_perfTransform_comp_rightAdjoint_iso
    (hpf : ∀ P, Perf Y₁ P → Perf Y₂ ((transformOver f₁ f₂ K).obj P)) :
    Nonempty (perfTransform f₁ f₂ hpf ⋙ rightAdjointPerfTransform hS' hf₁ hf₂ hK h adjZ ≅
      𝟭 _) := by
  obtain ⟨-, hq, -⟩ := isEquivalenceOn_dqc_and_perf f₁ f₂ hS' hf₁ hf₂ hK h
  obtain ⟨e⟩ := nonempty_dqcTransform_comp_rightAdjoint_iso hS' hf₁ hf₂ hK h adjZ hq.prop_obj
  let j : (Perf Y₁).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory :=
    (Dqc Y₁).lift (Perf Y₁).ι fun P ↦
      qcohDerived_of_isPerfect_derivedCategoryB Y₁ _ P.property
  let a : (perfTransform f₁ f₂ hpf ⋙ rightAdjointPerfTransform hS' hf₁ hf₂ hK h adjZ) ⋙
      (Perf Y₁).ι ≅
        j ⋙ (dqcTransform hq.prop_obj ⋙ rightAdjointDqcTransform hS' hf₁ hf₂ hK adjZ) ⋙
          (Dqc Y₁).ι :=
    Functor.isoWhiskerRight (perfTransformCompιIso f₁ f₂ hpf)
      (spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
        (BaseChange.rightAdjointKernel f₁ f₂
          (BaseChange.isQcqsHom_snd_of_isProperHom f₁ f₂ hS' hf₁ hf₂) adjZ ⟨K, hK.dqc⟩).obj)
  exact ⟨((Perf Y₁).fullyFaithfulι.whiskeringRight _).preimageIso
    (a ≪≫ Functor.isoWhiskerLeft j (Functor.isoWhiskerRight e (Dqc Y₁).ι))⟩

/-- `Φ_K : Perf(Y₁) ⥤ Perf(Y₂)` for a kernel `K` whose integral transform restricts to an
equivalence on `D^b_coh`.  An abbreviation, so that the results on `perfTransform` apply. -/
abbrev partnersPerfTransform : (Perf Y₁).FullSubcategory ⥤ (Perf Y₂).FullSubcategory :=
  perfTransform f₁ f₂ (isEquivalenceOn_dqc_and_perf f₁ f₂ hS' hf₁ hf₂ hK h).2.2.prop_obj

/-- `partnersPerfTransform` is an equivalence ([GL26, Lemma 10.9]). -/
theorem isEquivalence_partnersPerfTransform :
    (partnersPerfTransform hS' hf₁ hf₂ hK h).IsEquivalence :=
  (isEquivalence_perfTransform_iff f₁ f₂ _).2
    (isEquivalenceOn_dqc_and_perf f₁ f₂ hS' hf₁ hf₂ hK h).2.2

/-- **Lemma 4.6** (`lem:Gorenstein_alt_proof2`).  Let `f_i : Y_i ⟶ S'` be proper morphisms to a
Noetherian algebraic space, `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)` a kernel such that `Φ_K` restricts to an
equivalence `D^b_coh(Y₁) ≌ D^b_coh(Y₂)`, and `𝕊₁` an `f₁`-Serre functor.  With
`𝕊₂ = Φ_K ∘ 𝕊₁ ∘ Φ_{𝐑𝓗om(K, p₂^! 𝒪_{Y₂})}` there is an isomorphism
`Rf₁_* R𝓗om(Q, 𝕊₁(P)) ≅ Rf₂_* R𝓗om(Φ_K(Q), 𝕊₂(Φ_K(P)))`, natural in `P, Q ∈ Perf(Y₁)`.

Source statement: Let $f_i\colon Y_i \to S$ be proper flat morphisms of Noetherian algebraic
spaces.  Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $S$-partners given by
$B\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$.  Denote by $p_i\colon Y_1\times_S Y_2 \to Y_i$
the projections.  If $\mathbb{S}_1$ is an $f_1$-Serre functor, then there are natural isomorphisms
for all $P,Q\in \operatorname{Perf}(Y_1)$: $\mathbf{R}(f_2)_\ast
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (\Phi_B (Q), \mathbb{S}_2 (\Phi_B (P)))
\cong \mathbf{R}(f_1)_\ast \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (Q,
\mathbb{S}_1 (P))$ where $\mathbb{S}_2 := \Phi_B \circ \mathbb{S}_1 \circ
\Phi_{\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(B,p_2^! \mathcal{O}_{Y_2})}$.  Here,
$\Phi_{\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(B,p_2^! \mathcal{O}_{Y_2})}$ denotes
the integral transform from $D_{\operatorname{qc}}(Y_2)$ to $D_{\operatorname{qc}}(Y_1)$, i.e.\ the
roles of $p_1$ and $p_2$ are interchanged.

The outer internal Homs are those of `D(𝒪)`, as in the definition of a relative Serre functor; the
kernel is `BaseChange.rightAdjointKernel`, with `p₂^× ≅ p₂^!`.  Flatness of the `f_i` is not
needed, and the `Y_i` are Noetherian because they are proper over `S'`. -/
@[paper GL26b "lem:Gorenstein_alt_proof2"]
def pushSheafHomSerreTransformIso (𝕊₁ : SerreFunctor f₁) :
    (Perf Y₁).ι.op ⋙ pushSheafHom f₁ ⋙
        (Functor.whiskeringLeft _ _ _).obj (𝕊₁.equivalence.functor ⋙ (Perf Y₁).ι) ≅
      (partnersPerfTransform hS' hf₁ hf₂ hK h).op ⋙ ((Perf Y₂).ι.op ⋙ pushSheafHom f₂ ⋙
        (Functor.whiskeringLeft _ _ _).obj
          ((rightAdjointPerfTransform hS' hf₁ hf₂ hK h adjZ ⋙ 𝕊₁.equivalence.functor ⋙
            partnersPerfTransform hS' hf₁ hf₂ hK h) ⋙ (Perf Y₂).ι)) ⋙
        (Functor.whiskeringLeft _ _ _).obj (partnersPerfTransform hS' hf₁ hf₂ hK h) :=
  pushSheafHomSerreIso f₁ f₂ hK.dqc
    (IntegralTransform.isQuasiCompact_of_isProper (BaseChange.isProperHom_snd hf₁))
    (IntegralTransform.isQuasiSeparated_of_isProper (BaseChange.isProperHom_snd hf₁))
    (isEquivalenceOn_dqc_and_perf f₁ f₂ hS' hf₁ hf₂ hK h).2.1.fullyFaithfulOn
    (IntegralTransform.isQuasiCompact_of_isProper hf₁)
      (IntegralTransform.isQuasiSeparated_of_isProper hf₁)
    (IntegralTransform.isQuasiCompact_of_isProper hf₂)
      (IntegralTransform.isQuasiSeparated_of_isProper hf₂) _ 𝕊₁
    (nonempty_perfTransform_comp_rightAdjoint_iso hS' hf₁ hf₂ hK h adjZ _).some

/-- **The `f₂`-Serre functor `Φ_K ∘ 𝕊₁ ∘ Φ_{𝐑𝓗om(K, p₂^! 𝒪_{Y₂})}`** of an `f₁`-Serre functor
`𝕊₁`, for a kernel `K` whose integral transform restricts to an equivalence
`D^b_coh(Y₁) ≌ D^b_coh(Y₂)`. -/
def partnersSerreFunctor (𝕊₁ : SerreFunctor f₁) : SerreFunctor f₂ :=
  have := isEquivalence_partnersPerfTransform hS' hf₁ hf₂ hK h
  transferSerreFunctor f₁ f₂ hK.dqc
    (IntegralTransform.isQuasiCompact_of_isProper (BaseChange.isProperHom_snd hf₁))
    (IntegralTransform.isQuasiSeparated_of_isProper (BaseChange.isProperHom_snd hf₁))
    (isEquivalenceOn_dqc_and_perf f₁ f₂ hS' hf₁ hf₂ hK h).2.1.fullyFaithfulOn
    (IntegralTransform.isQuasiCompact_of_isProper hf₁)
      (IntegralTransform.isQuasiSeparated_of_isProper hf₁)
    (IntegralTransform.isQuasiCompact_of_isProper hf₂)
      (IntegralTransform.isQuasiSeparated_of_isProper hf₂) _ 𝕊₁
    (nonempty_perfTransform_comp_rightAdjoint_iso hS' hf₁ hf₂ hK h adjZ _).some

end RightAdjoint

end DCAG.Invariance
