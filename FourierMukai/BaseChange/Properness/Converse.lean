/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.Properness.PerfectnessCoincide
public import FourierMukai.RelativelyQuasiPerfect.Adjoint

/-!
# GL26 Proposition 6.2: `f`-quasi-perfect implies `f`-perfect

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), **Proposition 6.2** (`prop:stacky_all_coincide`): let `f : Y ⟶ X` be a proper
morphism of Noetherian algebraic spaces and `E ∈ D^-_coh(Y)`.  Then `E` is `f`-perfect if and only
if it is `f`-quasi-perfect; in such a case `E` has bounded cohomology.  Moreover, if `f : Y ⟶ X` is
any morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)` is
pseudo-coherent, bounded above and `f`-quasi-perfect, then `E` is `f`-perfect.

## Main results

* `hom_shift_tensorObj_pull_eq_zero`: the vanishing of `Hom(G[t], E ⊗^L Lf^*A)` for `t ≫ 0` in the
  proof of the last claim.
* `isRelativelyPerfect_of_isQuasiPerfect`: the last claim of Proposition 6.2: `f` a morphism of
  quasi-compact quasi-separated algebraic spaces (`IsQcqsHom` with `X` quasi-compact) and
  `E ∈ D_qc(Y)` pseudo-coherent, bounded above and `f`-quasi-perfect.  Then `E` is `f`-perfect.
* `isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh`: **Proposition 6.2, "⇐"**, as in GL26 (`f`
  proper, `X`, `Y` Noetherian, `E ∈ D^-_coh(Y)`).
* `isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`: **Proposition 6.2**, first part, with
  `isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect` for "⇒" and the
  boundedness.

Everything is from theorems of AxiomMath, and, for "⇒", GL26 Proposition 3.12 (3) ⇒ (1)
(`Perfectness.perf_of_tensorPointBounded`).

## Implementation notes

### Proof of the last claim

Let `A ∈ D^b_qc(X)` and `M = E ⊗^L Lf^*A ∈ D_qc(Y)`.

* `M` is bounded above: `E` is, `Lf^*` is right `t`-exact and so is `⊗^L` (Stacks 06YU).
* `M` is bounded below, by GL26 Lemma 6.1 (`lem:boundedness_via_coaisle`) for a compact generator
  `G` of `D_qc(Y)`: by Theorem 5.18
  (`RelativelyQuasiPerfect.pushTensorQcHomDualizingAdjPullTensor`), with `K₀ = 𝐑𝓗om(E, f^×𝒪_X)`,
  `Hom(G[t], E ⊗^L Lf^*A) ≅ Hom(Rf_*(G[t] ⊗^L K₀), A) ≅ Hom(Rf_*(G ⊗^L K₀)[t], A)`, and
  `Rf_*(G ⊗^L K₀)` is perfect (`K₀` is `f`-quasi-perfect, Lemma 5.10), hence in `D^{≤ c}` for some
  `c`, while `A ∈ D^{≥ a}`: the group vanishes for `t > c - a`.

The "⇐" of the first part is the special case `E ∈ D^-_coh(Y)`
(`isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh`): `D^-_coh` enters as "pseudo-coherent and
bounded above" (Stacks 08IK).

### Non-vacuity

`FourierMukaiExamples/BaseChange/Properness.lean`
(`FourierMukai.Examples.isQuasiPerfect_of_isRelativelyPerfect_nonVacuity`: Noetherian base, `f = 𝟙`
proper, `E = 0 ∈ D^-_coh`, which is `f`-perfect and `f`-quasi-perfect).

## References

* [GL26] Propositions 3.12 and 6.2, Lemma 6.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 06YU, 073B, 08IK, 0E55.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace FourierMukai.RelativelyPerfect

open FourierMukai.Duality FourierMukai.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Converse

/-- Let `E ∈ D_qc(Y)` be pseudo-coherent and `f`-quasi-perfect, and `K₀ = 𝐑𝓗om(E, f^×𝒪_X)`.  If
`Rf_*(G ⊗^L K₀) ∈ D^{≤ c}` and `A ∈ D^{≥ a}`, then `Hom(G[t], E ⊗^L Lf^*A) = 0` for `t > c - a`: by
Theorem 5.18 this group is `Hom(Rf_*(G ⊗^L K₀)[t], A)`. -/
theorem hom_shift_tensorObj_pull_eq_zero {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj)
    (hEpc : AlgebraicSpace.IsPseudoCoherent Y E.obj)
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) {c : ℤ}
    (hc : ((push f).obj (tensorObj (qcObj G)
      ((qcHom adjY E).obj (dualizingQc f hf)).obj)).IsLE c)
    (A : (Dqc X).FullSubcategory) {a : ℤ} (hA : A.obj.IsGE a) {t : ℤ} (ht : c - a < t)
    (g : (qcObj G)⟦t⟧ ⟶ tensorObj E.obj ((pull f).obj A.obj)) : g = 0 := by
  let K₀ : (Dqc Y).FullSubcategory := (qcHom adjY E).obj (dualizingQc f hf)
  let adj := pushTensorQcHomDualizingAdjPullTensor f hf hXqc adjY E hE hEpc
  -- `G[t]` as an object of `D_qc(Y)`
  let Gt : (Dqc Y).FullSubcategory := ⟨(qcObj G)⟦t⟧, (Dqc Y).le_shift t _ G.property⟩
  -- the source of the adjunct is `Rf_*(G ⊗^L K₀)[t] ∈ D^{≤ c - t}`
  let _ : (push f).CommShift ℤ := instCommShiftPush f
  have e : (push f).obj (tensorObj ((qcObj G)⟦t⟧) K₀.obj) ≅
      ((push f).obj (tensorObj (qcObj G) K₀.obj))⟦t⟧ :=
    (push f).mapIso ((((tensor Y).flip.obj K₀.obj).commShiftIso t).app (qcObj G)) ≪≫
      ((push f).commShiftIso t).app _
  have hc' : DerivedCategory.TStructure.t.IsLE
      ((push f).obj (tensorObj (qcObj G) K₀.obj)) c := hc
  have h₁ : (((push f).obj (tensorObj (qcObj G) K₀.obj))⟦t⟧).IsLE (c - t) :=
    DerivedCategory.TStructure.t.isLE_shift _ c t (c - t) (by lia)
  have h₂ : ((push f).obj (tensorObj ((qcObj G)⟦t⟧) K₀.obj)).IsLE (c - t) :=
    DerivedCategory.TStructure.t.isLE_of_iso e.symm (c - t)
  have h₀ (φ : (tensorQcRight K₀ ⋙ pushQc f hf.qc hf.qs).obj Gt ⟶ A) : φ.hom = 0 :=
    DerivedCategory.TStructure.t.zero_of_isLE_of_isGE φ.hom (c - t) a (by lia) h₂ hA
  have hg : (ObjectProperty.homMk g : Gt ⟶ (pullQc f ⋙ tensorQc E).obj A) =
      ObjectProperty.homMk 0 :=
    (adj.homEquiv Gt A).symm.injective (ObjectProperty.hom_ext _ ((h₀ _).trans (h₀ _).symm))
  exact congrArg (fun φ ↦ φ.hom) hg

/-- **`f`-quasi-perfect ⇒ `f`-perfect** (GL26 Proposition 6.2, `prop:stacky_all_coincide`, last
claim): let `f : Y ⟶ X` be a morphism of quasi-compact quasi-separated algebraic spaces
(`IsQcqsHom`: `Y` quasi-compact quasi-separated, `X` quasi-separated, `f` quasi-compact and
quasi-separated; and `X` quasi-compact), and let
`E ∈ D_qc(Y)` be pseudo-coherent, bounded above and `f`-quasi-perfect.  Then `E` is `f`-perfect:
`E ⊗^L Lf^*A ∈ D^b_qc(Y)` for every `A ∈ D^b_qc(X)`.

Proof (module docstring): bounded above directly; bounded below by Lemma 6.1 for a compact
generator `G` of `D_qc(Y)`, since `Hom(G[t], E ⊗^L Lf^*A) ≅ Hom(Rf_*(G ⊗^L K₀)[t], A)`
(Theorem 5.18) vanishes for `t ≫ 0`, `Rf_*(G ⊗^L K₀)` being perfect (Lemma 5.10). -/
theorem isRelativelyPerfect_of_isQuasiPerfect_of_isQcqsHom {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X)
    (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y}
    (hEpc : AlgebraicSpace.IsPseudoCoherent Y E) {b : ℤ} (hEb : E.IsLE b)
    (hE : IsQuasiPerfect f E) :
    RelativelyPerfect.IsRelativelyPerfect f E := by
  refine ⟨hE.1, fun A hA ↦ ?_⟩
  obtain ⟨⟨a, b', hAa, hAb⟩, hAq⟩ := (Perfectness.dbqc_iff A).1 hA
  let E' : (Dqc Y).FullSubcategory := ⟨E, hE.1⟩
  let adjY := coheratorAdj Y hf.srcQc hf.srcQs
  let K₀ : (Dqc Y).FullSubcategory := (qcHom adjY E').obj (dualizingQc f hf)
  have hK₀ : IsQuasiPerfect f K₀.obj :=
    isQuasiPerfect_qcHom_dualizing f hf hXqc adjY E' hE hEpc
  have hMq : Dqc Y (tensorObj E ((pull f).obj A)) :=
    AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor Y E _ hE.1
    (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f A hAq)
  refine (Perfectness.dbqc_iff _).2 ⟨?_, hMq⟩
  -- bounded above
  have hpl : ((pull f).obj A).IsLE b' := isLE_smallEtaleDerivedModulePullback_obj f A b' hAb
  have hMb : (tensorObj E ((pull f).obj A)).IsLE (b + b') := isLE_tensorObj E ((pull f).obj A) b b'
  -- bounded below: Lemma 6.1 for a compact generator `G` of `D_qc(Y)`
  obtain ⟨G, hG⟩ := exists_isCompactGeneratorQc Y hf.srcQc
    hf.srcQs
  have hGp : Perf Y (qcObj G) := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Y hf.srcQc
    hf.srcQs G).1 hG.1
  -- `P = Rf_*(G ⊗^L K₀)` is perfect, hence bounded above
  have hP : Perf X ((push f).obj (tensorObj (qcObj G) K₀.obj)) :=
    RingedSite.IsPerfect.of_iso _ (hK₀.2 _ hGp)
      ((push f).mapIso (((tensorBraiding Y).app K₀.obj).app (qcObj G)))
  obtain ⟨c, hc⟩ := AlgebraicGeometry.Space.exists_isLE_of_isPerfect hXqc _ hP
  have h61 := exists_isGE_iff_forall_shift_hom_eq_zero Y
      hf.srcQc
    hf.srcQs G hG _ hMq
  obtain ⟨a₀, ha₀⟩ := h61.2 ⟨max 0 (c - a + 1), le_max_left _ _, fun t ht g ↦
    hom_shift_tensorObj_pull_eq_zero f hf hXqc adjY E' hE hEpc G hc ⟨A, hAq⟩ hAa
      (by have := le_max_right 0 (c - a + 1); lia) g⟩
  exact ⟨a₀, b + b', ha₀, hMb⟩

/-! ### Proposition 6.2 -/

/-- **Proposition 6.2, "⇐"** (`prop:stacky_all_coincide`): for a proper morphism `f : Y ⟶ X` of
Noetherian algebraic spaces and `E ∈ D^-_coh(Y)`, if `E` is `f`-quasi-perfect then `E` is
`f`-perfect.  From theorems of AxiomMath.  As in GL26, this is the special case of the last claim
(`isRelativelyPerfect_of_isQuasiPerfect`); `D^-_coh` enters as "pseudo-coherent and bounded above"
(Stacks 08IK). -/
theorem isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh {Y X :
    AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    {E : D B S hS Y} (hE : DminusCoh Y E) (hq : IsQuasiPerfect f E) :
    RelativelyPerfect.IsRelativelyPerfect f E := by
  obtain ⟨b, hb⟩ := hE.1
  exact isRelativelyPerfect_of_isQuasiPerfect_of_isQcqsHom
    f
    ⟨hY.1, hY.2.1, hX.2.1, hf.2.1.2, isQuasiSeparated_of_isSeparated B S hS hf.1⟩ hX.1
    (isPseudoCoherent_of_dminusCoh hY hE) ((DerivedCategory.isLE_iff E b).2 hb) hq

/-- **Proposition 6.2** (`prop:stacky_all_coincide`), first part (the last claim is
`isRelativelyPerfect_of_isQuasiPerfect`): for a proper morphism `f : Y ⟶ X` of Noetherian algebraic
spaces and `E ∈ D^-_coh(Y)`, `E` is `f`-perfect iff it is `f`-quasi-perfect, and then
`E ∈ D^b_coh(Y)`. "⇒" and the boundedness:
`isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect` (Lemma 5.7, with
GL26 Proposition 3.12 (3) ⇒ (1), `Perfectness.perf_of_tensorPointBounded`).  "⇐":
`isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh`.  Otherwise AxiomMath theorems only.

Source statement: "Let $f\colon Y\to X$ be a proper morphism of Noetherian algebraic spaces. Choose
$E\in D^-_{\operatorname{coh}}(Y)$. Then $E$ is $f$-perfect if, and only if, it is
$f$-quasi-perfect. In such a case, $E$ has bounded cohomology. Moreover, if $f\colon Y \to X$ is any
morphism of quasi-compact quasi-separated algebraic spaces and $E\in D_{\operatorname{qc}}(Y)$ is
pseudocoherent, bounded above, and $f$-quasi-perfect, then $E$ is $f$-perfect."  This declaration is
the first two sentences; the last is `isRelativelyPerfect_of_isQuasiPerfect`. -/
@[paper GL26 "prop:stacky_all_coincide" "(first claims)"]
theorem isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hX : IsNoetherianSpace X)
    (hY : IsNoetherianSpace Y) (hf : IsProperHom f) (E : D B S hS Y) (hE : DminusCoh Y E) :
    (RelativelyPerfect.IsRelativelyPerfect f E ↔ IsQuasiPerfect f E) ∧
      (RelativelyPerfect.IsRelativelyPerfect f E → DbCoh Y E) := by
  have hmp := isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect
    f hX hY hf hE
  exact ⟨⟨fun h ↦ (hmp h).1, isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh
    f hX hY hf hE⟩,
    fun h ↦ (hmp h).2⟩

end Converse

end FourierMukai.BaseChange

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Proposition 6.2** (`prop:stacky_all_coincide`), last claim: let `f : Y ⟶ X`
be a morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)` pseudo-coherent,
bounded above and `f`-quasi-perfect.  Then `E` is `f`-perfect
(`BaseChange.isRelativelyPerfect_of_isQuasiPerfect_of_isQcqsHom`; `f` satisfies the hypotheses of
Stacks 0E55, Stacks 073B).

Source statement: "Let $f\colon Y\to X$ be a proper morphism of Noetherian algebraic spaces. Choose
$E\in D^-_{\operatorname{coh}}(Y)$. Then $E$ is $f$-perfect if, and only if, it is
$f$-quasi-perfect. In such a case, $E$ has bounded cohomology. Moreover, if $f\colon Y \to X$ is any
morphism of quasi-compact quasi-separated algebraic spaces and $E\in D_{\operatorname{qc}}(Y)$ is
pseudocoherent, bounded above, and $f$-quasi-perfect, then $E$ is $f$-perfect."  This declaration is
the last sentence; "bounded above" is `E.IsLE b` for some `b`. -/
@[paper GL26 "prop:stacky_all_coincide" "(last claim)"]
theorem isRelativelyPerfect_of_isQuasiPerfect
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) {E : D B S hS Y}
    (_hE : AlgebraicSpace.Dqc Y E)
    (hEpc : AlgebraicSpace.IsPseudoCoherent Y E)
    {b : ℤ} (hEb : E.IsLE b) (hQ : RelativelyPerfect.IsQuasiPerfect f E) :
      RelativelyPerfect.IsRelativelyPerfect f E :=
  isRelativelyPerfect_of_isQuasiPerfect_of_isQcqsHom
    f
    ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2 hXqs
      hYqc f.hom,
        isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal Y.2 hYqs
          f.hom⟩ hXqc hEpc
            hEb hQ

end FourierMukai.BaseChange
