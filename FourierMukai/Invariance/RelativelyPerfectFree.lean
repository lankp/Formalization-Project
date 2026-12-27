/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.Adjoints.Basic
public import FourierMukai.BaseChange.Adjoints.Transform
public import FourierMukai.BaseChange.BoundedCoherent.PreservationCriterion
public import FourierMukai.Equivalence.Induced
public import FourierMukai.Invariance.BoundedBelow
public import FourierMukai.Invariance.InducedEquivalence
public import FourierMukai.Invariance.Intrinsic
public import FourierMukai.Openness.ProperPushforward
public import FourierMukai.Statements.Notions

/-!
# GL26 Remark 2.7 over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.1,
**Remark 2.7** (`rem:rel_perfect_is_free`): let `f_i : Y_i ⟶ S'` be proper morphisms of Noetherian
algebraic spaces and `K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`.  If `Φ_K` induces an equivalence on any of
`D_qc`, `D^-_coh`, `D^b_coh` or `Perf`, then `K` is relatively perfect over each `Y_i`.

## Main results

`isRelPerfOver_of_isEquivalenceOn` (Remark 2.7): `Φ_K : D_qc(Y₁) ⟶ D_qc(Y₂)` is
exact and preserves coproducts (it is a left adjoint, `BaseChange.transformAdj`), so by
Remark 2.6 (`isEquivalenceOn_tfae`) an equivalence on any of `D_qc`, `D^-_coh`, `D^b_coh` or `Perf`
is an equivalence
on all four; in particular `Φ_K(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)` and `Φ_K(Perf(Y₁)) ⊆ Perf(Y₂)`, and
Corollary 1.4 (`BaseChange.isRelativelyPerfect_iff_transformOver_preserves`) gives that `K` is
relatively perfect over each `Y_i`.  With it, `isEquivalenceOn_transformOver_tfae`
(Remark 10.10).

`dbCoh_of_isEquivalenceOn_transformOver` (Remark 6.3), through
`isRelPerfOverSnd_of_isEquivalenceOn_dqc` (Propositions 5.6 and 6.2).

## Implementation notes

### Formal statements

`Φ_K` on `D(𝒪)` is `IntegralTransform.transformOver f₁ f₂ K`; its restriction to `D_qc` is
`BaseChange.transform` (`Equivalence.transformDqcIso`), and "induces an equivalence on
`𝒮`" for the two is the same statement (`Equivalence.isEquivalenceOn_iff_of_iso`).

### Results used

GL26 Remark 2.6 (`isEquivalenceOn_tfae`) and GL26 Corollary 1.4
(`BaseChange.isRelativelyPerfect_iff_transformOver_preserves`), used by name, with the AxiomMath
theorems used in `BaseChange.transformAdj`.

## References

* [GL26] Remarks 2.6, 2.7, 6.3 and 10.10, Corollary 1.4.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08IK, 09M8.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Invariance

open FourierMukai.IntegralTransform

open FourierMukai.AlgebraicSpace FourierMukai.BaseChange FourierMukai.CategoricalPreliminaries
  FourierMukai.Equivalence FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Remark 10.10**: the equivalence case of Lemma 10.9 follows from Remark 2.6,
without relative perfectness of the kernel.  For `f_i : Y_i ⟶ S'` proper morphisms of Noetherian
algebraic spaces and `K ∈ D^-_coh(Y₁ ×_{S'} Y₂)` (Lemma 10.9 takes `f_i` moreover flat and
`K ∈ D^b_coh`), `Φ_K` induces an equivalence on `D_qc` iff on `D^-_coh` iff on `D^b_coh` iff on
`Perf`.  The other two sentences of the remark are commentary on the proof of Lemma 10.9.

Source statement: The equivalence case of \Cref{lem:equivalences_induced} follows from
\Cref{rmk:equivalences_induced}, even without relative perfection assumptions on $K$. Nonetheless,
\Cref{rmk:equivalences_induced} requires weak approximability. The following proof only uses
generation techniques (plus the relative perfection assumptions) and can be seen as an alternative
to the weak approximability argument. -/
@[paper GL26 "10.10"]
theorem isEquivalenceOn_transformOver_tfae
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hY₁ : IsNoetherianSpace Y₁) (hY₂ : IsNoetherianSpace Y₂) (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)} (hK : DminusCoh _ K) :
    List.TFAE [IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
      IsEquivalenceOn (DminusCoh Y₁) (DminusCoh Y₂) (transformOver f₁ f₂ K),
      IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
      IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)] := by
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have : (DminusCoh Y₂).IsClosedUnderIsomorphisms := ⟨fun e h ↦ dminusCoh_of_iso e h⟩
  have hKq : Dqc _ K := BaseChange.dqc_of_dminusCoh hK
  have hp₁ := isQcqsHom_fst f₁ f₂ hY₁ hW hf₂
  have hp₂ := isQcqsHom_snd f₁ f₂ hY₂ hW hf₁
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  -- `Φ_K` on `D_qc`: exact, and a left adjoint
  let F := pullQc (pullback.fst f₁ f₂) ⋙ tensorQcRight Kq ⋙
    pushQc (pullback.snd f₁ f₂) hp₂.qc hp₂.qs
  let i := eqToIso (BaseChange.transform_eq (pullback.fst f₁ f₂) _ hp₂.qc hp₂.qs Kq)
  let adj : F ⊣ _ := (transformAdj (pullback.fst f₁ f₂)
    (pullback.snd f₁ f₂) hp₁.qc hp₁.qs hp₂ (coheratorAdj _ hW.1 hW.2.1) Kq).ofNatIsoLeft i
  have hcop : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) F := fun I ↦
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape
  let e := Functor.isoWhiskerRight i.symm _ ≪≫ transformDqcIso f₁ f₂ hp₂.qc hp₂.qs Kq
  have h26' := isEquivalenceOn_tfae hY₁ hY₂ F hcop
  have e₁ := isEquivalenceOn_dqc_iff e
  have e₂ := (isEquivalenceOn_iff_of_iso e (fun _ h ↦ BaseChange.dqc_of_dminusCoh h)
    (fun _ h ↦ BaseChange.dqc_of_dminusCoh h)).trans (h26'.out 1 2).symm
  have e₃ := (isEquivalenceOn_iff_of_iso e dbCoh_le_dqc dbCoh_le_dqc).trans (h26'.out 1 3).symm
  have e₄ := (isEquivalenceOn_iff_of_iso e Perfectness.perf_le_dqc Perfectness.perf_le_dqc).trans
    (h26'.out 1 4).symm
  tfae_have 1 ↔ 2 := e₁.trans e₂.symm
  tfae_have 1 ↔ 3 := e₁.trans e₃.symm
  tfae_have 1 ↔ 4 := e₁.trans e₄.symm
  tfae_finish

/-- **Remark 2.7** (`rem:rel_perfect_is_free`): for `f_i : Y_i ⟶ S'` proper morphisms of
Noetherian algebraic spaces and `K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, if `Φ_K` induces an equivalence on
`D_qc`, `D^-_coh`, `D^b_coh` or `Perf`, then `K` is relatively perfect over each `Y_i`.  Proof:
`Φ_K` is an exact left adjoint on `D_qc`, so by Remark 2.6 (`isEquivalenceOn_tfae`) it
induces an equivalence on `D^b_coh` and on `Perf` (`isEquivalenceOn_transformOver_tfae`), and
Corollary 1.4 (`BaseChange.isRelativelyPerfect_iff_transformOver_preserves`) applies.

Source statement: "Let $f_i\colon Y_i\to S$ be proper morphisms of Noetherian algebraic spaces.
Let $K\in D^-_{coh}(Y_1\times_SY_2)$.  If $\Phi_K$ induces an equivalence on any of $D_{qc}$,
$D_{coh}^-$, $D_{coh}^b$ or $\operatorname{Perf}$, then \Cref{cor:preservation} and
\Cref{rmk:equivalences_induced} imply that $K$ is relatively perfect over each $Y_i$." -/
@[paper GL26 "rem:rel_perfect_is_free"]
theorem isRelPerfOver_of_isEquivalenceOn
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace S') (hY₁ : IsNoetherianSpace Y₁) (hY₂ : IsNoetherianSpace Y₂)
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (K : D B S hS (pullback f₁ f₂))
    (hK : DminusCoh _ K)
    (h : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K) ∨
      IsEquivalenceOn (DminusCoh Y₁) (DminusCoh Y₂) (transformOver f₁ f₂ K) ∨
      IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) ∨
      IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)) :
    IsRelPerfOverFst f₁ f₂ K ∧ IsRelPerfOverSnd f₁ f₂ K := by
  have ht := isEquivalenceOn_transformOver_tfae f₁ f₂ hY₁ hY₂ hf₁ hf₂ hK
  have hq : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K) := by
    rcases h with h | h | h | h
    · exact h
    · exact (ht.out 1 2).2 h
    · exact (ht.out 1 3).2 h
    · exact (ht.out 1 4).2 h
  have hb : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) := (ht.out 1 3).1 hq
  have hp : IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K) := (ht.out 1 4).1 hq
  obtain ⟨h14a, h14b⟩ := FourierMukai.BaseChange.isRelativelyPerfect_iff_transformOver_preserves
    f₁ f₂ hS'
      hf₁ hf₂ K hK
  exact ⟨h14a.2 hb.prop_obj, h14b.2 hp.prop_obj⟩

/-- Let `f_i : Y_i ⟶ S'` be proper morphisms to a Noetherian algebraic space and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  If `Φ_K` restricts to an equivalence `D^b_coh(Y₁) ≌ D^b_coh(Y₂)`, then
`K` is relatively perfect over each `Y_i` ([GL26, Remark 2.7]). -/
theorem isRelPerfOver_of_isEquivalenceOn_dbCoh
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K)
    (h : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) :
    IsRelPerfOverFst f₁ f₂ K ∧ IsRelPerfOverSnd f₁ f₂ K :=
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  isRelPerfOver_of_isEquivalenceOn f₁ f₂ hS' (isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    hY₂ hf₁ hf₂ K (dminusCoh_of_isPseudoCoherent hW hK.dqc hK.isPseudoCoherent)
    (.inr (.inr (.inl h)))

/-- Let `f_i : Y_i ⟶ S'` be morphisms of Noetherian algebraic spaces, `f₁` proper, and
`K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`.  If `Φ_K : D_qc(Y₁) ⥤ D_qc(Y₂)` is an equivalence, then `K` is
relatively perfect over `Y₂`.  An equivalence preserves compact objects, which are the perfect
complexes (Stacks 09M8), so `K` is quasi-perfect over `Y₂` (Proposition 5.6,
`isQuasiPerfect_snd_iff_perf_transformOver_obj`), hence relatively
perfect (Proposition 6.2, `BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`). -/
theorem isRelPerfOverSnd_of_isEquivalenceOn_dqc
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace S') (hY₁ : IsNoetherianSpace Y₁)
    (hY₂ : IsNoetherianSpace Y₂) (hf₁ : IsProperHom f₁)
    {K : D B S hS (pullback f₁ f₂)} (hK : DminusCoh _ K)
    (hΦ : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)) :
    IsRelPerfOverSnd f₁ f₂ K := by
  have hp₂ := isProperHom_snd (f₂ := f₂) hf₁
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ hp₂
  obtain ⟨hmap, hF⟩ := isEquivalenceOn_iff_exists.1 hΦ
  obtain ⟨hperf, -⟩ := isEquivalenceOn_perf_of_isEquivalence
    ((Dqc Y₂).lift ((Dqc Y₁).ι ⋙ transformOver f₁ f₂ K)
      fun A ↦ hmap A.obj A.property) hY₁.1 hY₁.2.1 hY₂.1 hY₂.2.1
  refine (BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh _ hY₂ hW hp₂ K hK).1.2 ?_
  exact (RelativelyQuasiPerfect.isQuasiPerfect_snd_iff_perf_transformOver_obj f₁ f₂
    hS'.1 hS'.2.1 hY₁.1 hY₁.2.1 hY₂.1 hY₂.2.1 K (BaseChange.dqc_of_dminusCoh hK)).2
      fun A hA ↦ hperf ⟨A, Perfectness.perf_le_dqc A hA⟩ hA

/-- **Remark 6.3** (`rem:pseudocoherent_kernel_inducing_equiv_is_bounded`): let
`f_i : Y_i ⟶ S'` be proper morphisms of Noetherian algebraic spaces and
`K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`.  If `Φ_K : D_qc(Y₁) ⥤ D_qc(Y₂)` is an equivalence, then
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  `K` is relatively perfect over `Y₂`
(`isRelPerfOverSnd_of_isEquivalenceOn_dqc`), hence bounded (Remark 4.2 (1)); and an object
of `D^-_coh` of a Noetherian space is pseudo-coherent (Stacks 08IK).  Only `f₁` has to be
proper.

Source statement: Let $f_i\colon Y_i\to S$ be proper morphisms of Noetherian algebraic spaces
for $i=1,2$. Let $K\in D_{\operatorname{coh}}^-(Y_1\times_SY_2)$. If the Fourier--Mukai transform
$\Phi_K\colon D_{\operatorname{qc}}(Y_1)\to D_{\operatorname{qc}}(Y_2)$ is an equivalence, then
$K\in D_{\operatorname{coh}}^b(Y_1\times_SY_2)$. -/
@[paper GL26 "rem:pseudocoherent_kernel_inducing_equiv_is_bounded"]
theorem dbCoh_of_isEquivalenceOn_transformOver
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace S') (hY₁ : IsNoetherianSpace Y₁)
    (hY₂ : IsNoetherianSpace Y₂) (hf₁ : IsProperHom f₁)
    {K : D B S hS (pullback f₁ f₂)} (hK : DminusCoh _ K)
    (hΦ : IsEquivalenceOn (AlgebraicSpace.Dqc Y₁) (AlgebraicSpace.Dqc Y₂) (transformOver f₁ f₂ K)) :
    DbCoh _ K :=
  dbCoh_iff.2 ⟨FourierMukai.RelativelyPerfect.dbqc_of_isRelativelyPerfect _
      (isRelPerfOverSnd_of_isEquivalenceOn_dqc f₁ f₂ hS' hY₁ hY₂ hf₁ hK hΦ),
    BaseChange.isPseudoCoherent_of_dminusCoh
      (BaseChange.isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂)
        hY₂ (BaseChange.isProperHom_snd hf₁)) hK⟩

end FourierMukai.Invariance
