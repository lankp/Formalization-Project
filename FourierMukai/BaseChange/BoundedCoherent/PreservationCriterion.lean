/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.BoundedCoherent.Converse
public import FourierMukai.BaseChange.Properness.PerfectnessCoincide
public import FourierMukai.RelativelyQuasiPerfect.Preservation
public import FourierMukai.BaseChange.Properness.Converse

/-!
# GL26 Corollary 1.4: kernels whose transform preserves `D^b_coh`, resp. `Perf`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Corollary 1.4** (`cor:preservation`): let `S` be a Noetherian algebraic space,
`f_i : Y_i ⟶ S` proper morphisms of algebraic spaces and `p_i : Y₁ ×_S Y₂ ⟶ Y_i` the
projections.  For `E ∈ D^-_coh(Y₁ ×_S Y₂)` the following are equivalent:

1. `E` is `p₁`-perfect (resp. `p₂`-perfect);
2. `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)` (resp. `Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`).

## Main results

* `isRelativelyPerfect_iff_transformOver_preserves`: **Corollary 1.4**, from Propositions 5.6, 6.2
  and 6.8.
* `transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect`: the implications (1) ⇒ (2), from
  Proposition 6.8 (1) ⇒ (2), Lemma 5.7 and Proposition 5.6 (1) ⇒ (2).
* `isRelativelyPerfect_snd_iff_transformOver_preserves_perf`: the case of `p₂`.

## Implementation notes

### Proof

* `p₁`: Proposition 6.8 (`prop:preservation_of_dbcoh`,
  `isRelativelyPerfect_iff_transformOver_preserves_dbCoh`).
* `p₂`: `E` is `p₂`-perfect if and only if it is `p₂`-quasi-perfect (Proposition 6.2,
  `BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), and this holds if and only if
  `Φ_E(Perf) ⊆ Perf` (Proposition 5.6,
  `RelativelyQuasiPerfect.isQuasiPerfect_snd_iff_perf_transformOver_obj`).

`E ∈ D^-_coh` enters as "`E ∈ D_qc` and pseudo-coherent" (Stacks 08IK on the Noetherian space
`Y₁ ×_S Y₂`).  "`Φ_E(𝒫) ⊆ 𝒬`" is `∀ A, 𝒫 A → 𝒬 (Φ_E A)`, as in
`isRelativelyPerfect_iff_transformOver_preserves_dbCoh`.

### Non-vacuity

`FourierMukaiExamples/BaseChange/BoundedCoherent.lean`
(`FourierMukai.Examples.nonVacuity_fibreTransform_preserves_dbCoh_and_perf`: the zero kernel lies in
`D^-_coh`).

## References

* [GL26] Corollary 1.4.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 08IK.
-/

public noncomputable section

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
theorem transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DminusCoh _ E) :
    (RelativelyPerfect.IsRelativelyPerfect (pullback.fst f₁ f₂) E →
        ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A)) ∧
      (RelativelyPerfect.IsRelativelyPerfect (pullback.snd f₁ f₂) E →
        ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A)) := by
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hP := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hEpc : AlgebraicSpace.IsPseudoCoherent _ E := isPseudoCoherent_of_dminusCoh hP hE
  exact ⟨fun hrel ↦ transformOver_preserves_dbCoh_of_isRelativelyPerfect
      f₁ f₂ hS' hf₁ hf₂ (dqc_of_dminusCoh hE) hEpc hrel,
    fun hrel ↦ RelativelyQuasiPerfect.perf_transformOver_obj_of_isQuasiPerfect_snd f₁ f₂
      (isQuasiPerfect_of_isRelativelyPerfect
        (pullback.snd f₁ f₂) hY₂ hP (isProperHom_snd hf₁) hEpc hrel)⟩

/-- **Corollary 1.4, the `p₂` half** (`cor:preservation`): for a Noetherian algebraic space `S'`,
proper `f_i : Y_i ⟶ S'` and `E ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, `E` is `p₂`-perfect iff
`Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`.  From Proposition 6.2
(`BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`) and Proposition 5.6: `p₂`-perfect
⇔ `p₂`-quasi-perfect ⇔ `Φ_E(Perf) ⊆ Perf`. -/
theorem isRelativelyPerfect_snd_iff_transformOver_preserves_perf
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DminusCoh _ E) :
    RelativelyPerfect.IsRelativelyPerfect (pullback.snd f₁ f₂) E ↔
      ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A) := by
  have hY₁ := isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hP := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  exact ((FourierMukai.BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh
      (pullback.snd f₁ f₂) hY₂ hP (isProperHom_snd hf₁) E hE).1).trans
    (RelativelyQuasiPerfect.isQuasiPerfect_snd_iff_perf_transformOver_obj f₁ f₂
      hS'.1 hS'.2.1 hY₁.1 hY₁.2.1 hY₂.1
      hY₂.2.1 E (dqc_of_dminusCoh hE))

/-- **Corollary 1.4** (`cor:preservation`): for a Noetherian
algebraic space `S'`, proper morphisms `f_i : Y_i ⟶ S'` and `E ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, `E` is
`p₁`-perfect iff `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`, and `E` is `p₂`-perfect iff
`Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`.  The case of `p₁` is Proposition 6.8, that of `p₂` Propositions 5.6 and
6.2.

Source statement: "Let $S$ be a Noetherian algebraic space. Consider proper morphisms of algebraic
spaces $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$. Denote by $p_i\colon Y_1 \times_{S} Y_2 \to
Y_i$ the natural projections. For any $E\in D^-_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$, the
following are equivalent: (1) $E$ is $p_1$-perfect (resp.\ $p_2$-perfect) (2) $\Phi_E
(D^b_{\operatorname{coh}}(Y_1))\subseteq D^b_{\operatorname{coh}}(Y_2)$ (resp.\ $\Phi_E
(\operatorname{Perf}(Y_1))\subseteq \operatorname{Perf}(Y_2)$)."  The statement is the printed one,
both cases as a conjunction. -/
@[paper GL26 "cor:preservation"]
theorem isRelativelyPerfect_iff_transformOver_preserves
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (E : D B S hS (pullback f₁ f₂)) (hE : DminusCoh _ E) :
    (RelativelyPerfect.IsRelativelyPerfect (pullback.fst f₁ f₂) E ↔
        ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A)) ∧
      (RelativelyPerfect.IsRelativelyPerfect (pullback.snd f₁ f₂) E ↔
        ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A)) := by
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hP := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  exact ⟨isRelativelyPerfect_iff_transformOver_preserves_dbCoh f₁ f₂ hS' hf₁ hf₂ E
      (dqc_of_dminusCoh hE) (isPseudoCoherent_of_dminusCoh hP hE),
    isRelativelyPerfect_snd_iff_transformOver_preserves_perf f₁ f₂ hS' hf₁ hf₂ hE⟩

end

end FourierMukai.BaseChange
