/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.BaseChange.BoundedCoherent.Converse
import FourierMukai.BaseChange.Properness.PerfectnessCoincide
import FourierMukai.RelativelyQuasiPerfect.Preservation

/-!
# GL26 Corollary 1.4: kernels whose transform preserves `D^b_coh`, resp. `Perf`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Corollary 1.4** (`cor:preservation`): let `S` be a Noetherian algebraic space,
`f_i : Y_i ⟶ S` proper morphisms of algebraic spaces and `p_i : Y₁ ×_S Y₂ ⟶ Y_i` the
projections.  For `E ∈ D^-_coh(Y₁ ×_S Y₂)` the following are equivalent:

1. `E` is `p₁`-perfect (resp. `p₂`-perfect);
2. `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)` (resp. `Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`).

## What is proved

* `RelativelyPerfectIffPreservesStatement`: the statement, as in GL26.
* `isRelativelyPerfect_iff_transformOver_preserves_of_isRelativelyPerfect_tfae`: **Corollary 1.4
  from Theorem 1.3**
  (`h13 : Statements.IsRelativelyPerfectTFAEStatement`, GL26 `thm:stacky_all_coincide`, proved in
  `FourierMukaiFull`, `isRelativelyPerfect_tfae_unconditional`, from
  `Properness.isRelativelyPerfect_tfae_of_closedPointResidue`), by GL26's proof:
  "combine Propositions 5.6, 6.2 and 6.8".
* `transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect`: the implications (1) ⇒ (2), **without
  Theorem 1.3**.
* `isRelativelyPerfect_snd_iff_transformOver_preserves_perf`: the `p₂` half ("`p₂`-perfect iff
  `Φ_E(Perf) ⊆ Perf`"), from Proposition 6.2, which is proved
  (`Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`); Theorem 1.3 is not used.

## Proof

* `p₁`: GL26 Proposition 6.8 (`prop:preservation_of_dbcoh`;
  `isRelativelyPerfect_iff_transformOver_preserves_dbCoh`, whose converse uses Theorem 1.3 and Lemma
  5.4).
* `p₂`, (1) ⇒ (2): `E` is `p₂`-quasi-perfect (GL26 Lemma 5.7,
  `Properness.isQuasiPerfect_of_isRelativelyPerfect_of_perfOfTensorPointBounded`; the proved half of
  Proposition 6.2), so `Φ_E(Perf) ⊆ Perf` (Proposition 5.6, (1) ⇒ (2)).
* `p₂`, (2) ⇒ (1): `E` is `p₂`-quasi-perfect (Proposition 5.6, (2) ⇒ (1), with Lemma 5.4), hence
  `p₂`-perfect by Proposition 6.2, "⇐"
  (`Properness.isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh`).

The step "`Φ_E(D^b_coh) ⊆ D^b_coh` ⇒ `p₁`-perfect" (Proposition 6.8, "⇐") uses Theorem 1.3,
(2) ⇒ (1), and Lemma 5.4, proved in `FourierMukaiFull`; Corollary 1.4 as printed is
`SpacesVerified.isRelativelyPerfect_iff_transformOver_preserves_unconditional`.

`E ∈ D^-_coh` enters as "`E ∈ D_qc` and pseudo-coherent" (Stacks 08IK on the Noetherian space
`Y₁ ×_S Y₂`).  "`Φ_E(𝒫) ⊆ 𝒬`" is `∀ A, 𝒫 A → 𝒬 (Φ_E A)`, as in
`IsRelativelyPerfectFstIffPreservesDbCohStatement`.

## Hypotheses

`h13` (see above); `h54 : BoxGeneration.BoxObjIsCompactGeneratorQcStatement` and
`h312 : Properness.PerfOfTensorPointBoundedStatement` (proved in `FourierMukaiFull`); the AxiomMath
inputs of `isRelativelyPerfect_iff_transformOver_preserves_dbCoh`, of Lemma 5.7 and of
`QuasiPerfectRest.isQuasiPerfect_snd_iff_perf_transformOver_obj`.

## Non-vacuity

`FourierMukai/BaseChange/BoundedCoherent/NonVacuity.lean`
(`nonVacuity_fibreTransform_preserves_dbCoh_and_perf`: the zero kernel lies in `D^-_coh`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Dbcoh

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BoxGeneration
open RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Properness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- **Corollary 1.4** (`cor:preservation`), the statement of the paper: for a Noetherian
algebraic space `S'`, proper morphisms `f_i : Y_i ⟶ S'` and `E ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, `E` is
`p₁`-perfect iff `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`, and `E` is `p₂`-perfect iff
`Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`.  No gap.  Proved from Theorem 1.3 in
`isRelativelyPerfect_iff_transformOver_preserves_of_isRelativelyPerfect_tfae`. -/
def RelativelyPerfectIffPreservesStatement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains
    S) : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S'),
    IsNoetherianSpace hZ S' → IsProperHom f₁ → IsProperHom f₂ →
    ∀ E : D B S hS (pullback f₁ f₂), DminusCoh _ E →
      (IsRelativelyPerfect (pullback.fst f₁ f₂) E ↔
          ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A)) ∧
        (IsRelativelyPerfect (pullback.snd f₁ f₂) E ↔
          ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A))

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section

variable (h312 : PerfOfTensorPointBoundedStatement (B := B) (S := S) (hS := hS))
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h08IKp : Properness.Tag08IKInput B S hS)
  (hle : TensorIsLEInput B S hS)
  (hpt : PerfectTensorPseudoCoherentInput B S hS) (hN : ProperNoetherianInput B S hS)
  (h08GK : Tag08GKInput B S hS) (hps : ProperFiniteTypeSupportInput B S hS)
  (hft : CoherentFiniteTypeInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)

include h312 h08H4 h08IKp hle hpt hN h08GK hps
  hft h08IN hO hLE hGE hGEt hLEt in
/-- **Corollary 1.4, (1) ⇒ (2)** (`cor:preservation`), without Theorem 1.3: for a Noetherian
algebraic space `S'`, proper `f_i : Y_i ⟶ S'` and `E ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, if `E` is
`p₁`-perfect then `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`, and if `E` is `p₂`-perfect then
`Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)` (Proposition 6.8 (1) ⇒ (2); Lemma 5.7 and Proposition 5.6
(1) ⇒ (2)). -/
theorem transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DminusCoh _ E) :
    (IsRelativelyPerfect (pullback.fst f₁ f₂) E →
        ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A)) ∧
      (IsRelativelyPerfect (pullback.snd f₁ f₂) E →
        ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A)) := by
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hP := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hEpc : IsPseudoCoherent _ E := isPseudoCoherent_of_dminusCoh h08IKp hZ hP hE
  exact ⟨fun hrel => transformOver_preserves_dbCoh_of_isRelativelyPerfect h08H4
      hle hpt hN h08GK hps hft hZ f₁ f₂ hS' hf₁ hf₂ (dqc_of_dminusCoh hE) hEpc hrel,
    fun hrel => QuasiPerfectRest.perf_transformOver_obj_of_isQuasiPerfect_snd f₁ f₂
      (isQuasiPerfect_of_isRelativelyPerfect_of_perfOfTensorPointBounded h312 h08IKp h08GK hps hft
          hpt h08IN hO
        hLE hGE hGEt hLEt hZ (pullback.snd f₁ f₂) hY₂ hP (isProperHom_snd hf₁) hEpc hrel)⟩

variable (h62 : IsRelativelyPerfectIffIsQuasiPerfectStatement (B := B) (S := S) (hS := hS))
  (h54 : ∀ hZ : B.Contains (⊤_ Scheme.{u}),
    BoxObjIsCompactGeneratorQcStatement (S := S) (hS := hS) hZ)
  (h09JB : QuasiPerfect.Tag09JBInput B S hS)

include h62 h54 h09JB h08IN
  hN in
/-- **Corollary 1.4, the `p₂` half** (`cor:preservation`): for a Noetherian algebraic space `S'`,
proper `f_i : Y_i ⟶ S'` and `E ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, `E` is `p₂`-perfect iff
`Φ_E(Perf(Y₁)) ⊆ Perf(Y₂)`.  From Proposition 6.2
(`h62 : Properness.IsRelativelyPerfectIffIsQuasiPerfectStatement`, proved by
`Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`) and Proposition 5.6 (`h54`, Lemma
5.4, is proved in `FourierMukaiFull`): `p₂`-perfect ⇔ `p₂`-quasi-perfect ⇔ `Φ_E(Perf) ⊆ Perf`. -/
theorem isRelativelyPerfect_snd_iff_transformOver_preserves_perf (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DminusCoh _ E) :
    IsRelativelyPerfect (pullback.snd f₁ f₂) E ↔
      ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hP := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  exact ((h62 hZ (pullback.snd f₁ f₂) hY₂ hP (isProperHom_snd hf₁) E hE).1).trans
    (QuasiPerfectRest.isQuasiPerfect_snd_iff_perf_transformOver_obj f₁ f₂ hZ h08IN
        h09JB
      (h54 hZ) hS'.1 hS'.2.1 hY₁.1 hY₁.2.1 hY₂.1
      hY₂.2.1 E (dqc_of_dminusCoh hE))

variable (h13 : IsRelativelyPerfectTFAEStatement B S hS)

include h312 h08H4 h08IKp hle hpt hN h08GK hps
  hft h08IN hO hLE hGE hGEt hLEt h13 h54
  h09JB in
/-- **Corollary 1.4** (`cor:preservation`), the statement of the paper, **conditional on
Theorem 1.3** (`h13 : Statements.IsRelativelyPerfectTFAEStatement`; `h54`, `h312` are proved in
`FourierMukaiFull`).  GL26's proof: Proposition 6.8 for `p₁`; for `p₂`, Proposition 5.6 and
Proposition 6.2 (Lemma 5.7 for "⇒", Theorem 1.3 (3) ⇒ (1) for "⇐"). -/
theorem isRelativelyPerfect_iff_transformOver_preserves_of_isRelativelyPerfect_tfae :
    RelativelyPerfectIffPreservesStatement B S hS := by
  intro hZ S' Y₁ Y₂ f₁ f₂ hS' hf₁ hf₂ E hE
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hP := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hEq : Dqc _ E := dqc_of_dminusCoh hE
  have hEpc : IsPseudoCoherent _ E := isPseudoCoherent_of_dminusCoh h08IKp hZ hP hE
  have hmp := transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect h312 h08H4
      h08IKp
    hle hpt hN h08GK hps hft h08IN hO hLE hGE hGEt hLEt hZ f₁ f₂ hS' hf₁
    hf₂ hE
  refine ⟨isRelativelyPerfect_iff_transformOver_preserves_dbCoh h13 h54
      h08H4
    hle hpt hN h08GK hps hft hGEt hLEt
    hZ f₁ f₂ hS' hf₁ hf₂ E hEq hEpc, hmp.2, fun h => ?_⟩
  refine ((h13 hZ (pullback.snd f₁ f₂) hY₂ hP (isProperHom_snd hf₁) E hEq hEpc).out 3 1).1 ?_
  exact (QuasiPerfectRest.isQuasiPerfect_snd_iff_perf_transformOver_obj f₁ f₂ hZ
      h08IN h09JB
    (h54 hZ) hS'.1 hS'.2.1 hY₁.1 hY₁.2.1 hY₂.1
    hY₂.2.1 E hEq).2 h

end

end RelativeFM.Spaces.Dbcoh
