/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.BoundedCoherent.Converse
import FourierMukai.BaseChange.Properness.PerfectnessCoincide
import FourierMukai.RelativelyQuasiPerfect.Preservation
import FourierMukai.BaseChange.Properness.Converse

/-!
# GL26 Corollary 1.4: kernels whose transform preserves `D^b_coh`, resp. `Perf`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Corollary 1.4** (`cor:preservation`): let `S` be a Noetherian algebraic space,
`f_i : Y_i ⟶ S` proper morphisms of algebraic spaces and `p_i : Y₁ ×_S Y₂ ⟶ Y_i` the
projections.  For `E ∈ D^-_coh(Y₁ ×_S Y₂)` the following are equivalent:

1. `E` is `p₁`-perfect (resp. `p₂`-perfect);
2. `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)` (resp. `Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`).

## What is proved

* `isRelativelyPerfect_iff_transformOver_preserves`: **Corollary 1.4**, from Propositions 5.6, 6.2
  and 6.8; it uses Theorem 1.3 (`thm:stacky_all_coincide`, `BaseChange.isRelativelyPerfect_tfae`).
* `transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect`: the implications (1) ⇒ (2), **without
  Theorem 1.3**.
* `isRelativelyPerfect_snd_iff_transformOver_preserves_perf`: the `p₂` half ("`p₂`-perfect iff
  `Φ_E(Perf) ⊆ Perf`"), from Proposition 6.2, which is proved
  (`BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`); Theorem 1.3 is not used.

## Proof

* `p₁`: GL26 Proposition 6.8 (`prop:preservation_of_dbcoh`;
  `isRelativelyPerfect_iff_transformOver_preserves_dbCoh`, whose converse uses Theorem 1.3 and Lemma
  5.4).
* `p₂`, (1) ⇒ (2): `E` is `p₂`-quasi-perfect (GL26 Lemma 5.7,
  `BaseChange.isQuasiPerfect_of_isRelativelyPerfect`; the proved half of
  Proposition 6.2), so `Φ_E(Perf) ⊆ Perf` (Proposition 5.6, (1) ⇒ (2)).
* `p₂`, (2) ⇒ (1): `E` is `p₂`-quasi-perfect (Proposition 5.6, (2) ⇒ (1), with Lemma 5.4), hence
  `p₂`-perfect by Proposition 6.2, "⇐"
  (`BaseChange.isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh`).

The step "`Φ_E(D^b_coh) ⊆ D^b_coh` ⇒ `p₁`-perfect" (Proposition 6.8, "⇐") uses Theorem 1.3,
(2) ⇒ (1), and Lemma 5.4.

`E ∈ D^-_coh` enters as "`E ∈ D_qc` and pseudo-coherent" (Stacks 08IK on the Noetherian space
`Y₁ ×_S Y₂`).  "`Φ_E(𝒫) ⊆ 𝒬`" is `∀ A, 𝒫 A → 𝒬 (Φ_E A)`, as in
`isRelativelyPerfect_iff_transformOver_preserves_dbCoh`.

## Implementation notes

The proof uses `isRelativelyPerfect_iff_transformOver_preserves_dbCoh`, Lemma 5.7 and
`RelativelyQuasiPerfect.isQuasiPerfect_snd_iff_perf_transformOver_obj`.

## Non-vacuity

`FourierMukaiExamples/BaseChange/BoundedCoherent.lean`
(`FourierMukai.Examples.nonVacuity_fibreTransform_preserves_dbCoh_and_perf`: the zero kernel lies in
`D^-_coh`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section

/-- **Corollary 1.4, (1) ⇒ (2)** (`cor:preservation`), without Theorem 1.3: for a Noetherian
algebraic space `S'`, proper `f_i : Y_i ⟶ S'` and `E ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, if `E` is
`p₁`-perfect then `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`, and if `E` is `p₂`-perfect then
`Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)` (Proposition 6.8 (1) ⇒ (2); Lemma 5.7 and Proposition 5.6
(1) ⇒ (2)). -/
theorem transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DminusCoh _ E) :
    (RelativelyPerfect.IsRelativelyPerfect (pullback.fst f₁ f₂) E →
        ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A)) ∧
      (RelativelyPerfect.IsRelativelyPerfect (pullback.snd f₁ f₂) E →
        ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A)) := by
  have hY₂ := isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hP := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hEpc : AlgebraicSpace.IsPseudoCoherent _ E := isPseudoCoherent_of_dminusCoh hZ hP hE
  exact ⟨fun hrel => transformOver_preserves_dbCoh_of_isRelativelyPerfect
      hZ f₁ f₂ hS' hf₁ hf₂ (dqc_of_dminusCoh hE) hEpc hrel,
    fun hrel => RelativelyQuasiPerfect.perf_transformOver_obj_of_isQuasiPerfect_snd f₁ f₂
      (isQuasiPerfect_of_isRelativelyPerfect
        hZ (pullback.snd f₁ f₂) hY₂ hP (isProperHom_snd hf₁) hEpc hrel)⟩

/-- **Corollary 1.4, the `p₂` half** (`cor:preservation`): for a Noetherian algebraic space `S'`,
proper `f_i : Y_i ⟶ S'` and `E ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, `E` is `p₂`-perfect iff
`Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`.  From Proposition 6.2
(`BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`) and Proposition 5.6: `p₂`-perfect
⇔ `p₂`-quasi-perfect ⇔ `Φ_E(Perf) ⊆ Perf`. -/
theorem isRelativelyPerfect_snd_iff_transformOver_preserves_perf (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DminusCoh _ E) :
    RelativelyPerfect.IsRelativelyPerfect (pullback.snd f₁ f₂) E ↔
      ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hP := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  exact ((FourierMukai.BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh hZ
      (pullback.snd f₁ f₂) hY₂ hP (isProperHom_snd hf₁) E hE).1).trans
    (RelativelyQuasiPerfect.isQuasiPerfect_snd_iff_perf_transformOver_obj f₁ f₂ hZ
      hS'.1 hS'.2.1 hY₁.1 hY₁.2.1 hY₂.1
      hY₂.2.1 E (dqc_of_dminusCoh hE))

/-- **Corollary 1.4** (`cor:preservation`): for a Noetherian
algebraic space `S'`, proper morphisms `f_i : Y_i ⟶ S'` and `E ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, `E` is
`p₁`-perfect iff `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`, and `E` is `p₂`-perfect iff
`Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`.  Proof: Proposition 6.8 for `p₁`; for `p₂`, Proposition 5.6 and
Proposition 6.2 (Lemma 5.7 for "⇒", Theorem 1.3 (3) ⇒ (1) for "⇐").

Source statement: "Let $S$ be a Noetherian algebraic space. Consider proper morphisms of algebraic
spaces $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$. Denote by $p_i\colon Y_1 \times_{S} Y_2 \to
Y_i$ the natural projections. For any $E\in D^-_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$, the
following are equivalent: (1) $E$ is $p_1$-perfect (resp.\ $p_2$-perfect) (2) $\Phi_E
(D^b_{\operatorname{coh}}(Y_1))\subseteq D^b_{\operatorname{coh}}(Y_2)$ (resp.\ $\Phi_E
(\operatorname{Perf}(Y_1))\subseteq \operatorname{Perf}(Y_2)$)."  The statement is the printed one,
both cases as a conjunction. -/
@[paper GL26 "cor:preservation"]
theorem isRelativelyPerfect_iff_transformOver_preserves
    (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (E : D B S hS (pullback f₁ f₂)) (hE : DminusCoh _ E) :
    (RelativelyPerfect.IsRelativelyPerfect (pullback.fst f₁ f₂) E ↔
        ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A)) ∧
      (RelativelyPerfect.IsRelativelyPerfect (pullback.snd f₁ f₂) E ↔
        ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hP := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hEq : Dqc _ E := dqc_of_dminusCoh hE
  have hEpc : AlgebraicSpace.IsPseudoCoherent _ E := isPseudoCoherent_of_dminusCoh hZ hP hE
  have hmp := transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect
    hZ f₁ f₂ hS' hf₁
    hf₂ hE
  refine ⟨isRelativelyPerfect_iff_transformOver_preserves_dbCoh
    hZ f₁ f₂ hS' hf₁ hf₂ E hEq hEpc, hmp.2, fun h => ?_⟩
  refine ((FourierMukai.BaseChange.isRelativelyPerfect_tfae hZ (pullback.snd f₁ f₂) hY₂ hP
      (isProperHom_snd hf₁) E hEq hEpc).out 3 1).1 ?_
  exact (RelativelyQuasiPerfect.isQuasiPerfect_snd_iff_perf_transformOver_obj f₁ f₂ hZ
    hS'.1 hS'.2.1 hY₁.1 hY₁.2.1 hY₂.1
    hY₂.2.1 E hEq).2 h

end

end FourierMukai.BaseChange
