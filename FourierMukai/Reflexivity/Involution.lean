/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Duality.ShriekCoherent
public import FourierMukai.Reflexivity.DplusCoh
public import FourierMukai.RelativelyQuasiPerfect.Bounded

/-!
# GL26 Lemma 8.5 (`lem:involution_for_f_perfect`), for the derived sheaf Hom

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §8,
**Lemma 8.5** (`lem:involution_for_f_perfect`): let `f : Y ⟶ X` be a proper morphism of
Noetherian algebraic spaces.  If `E` is an `f`-perfect pseudo-coherent complex on `Y`, there is a
canonical isomorphism `E ⟶ R𝓗om(R𝓗om(E, f^!𝒪_X), f^!𝒪_X)`; in fact `E` is derived
`f^!𝒪_X`-reflexive.

## Main results

`isIso_reflexMap_and_isDerivedReflexive_upperShriek`: the lemma.  It uses **Lemma 5.7**
(`lem:f_perf_implies_perf_preserved`, `BaseChange.isQuasiPerfect_of_isRelativelyPerfect`; the part
of Proposition 6.2, ⇒, that GL26's proof uses), **Lemma 5.15**
(`lem:upper_shriek_coherent_cohomology`, `Duality.dplusCoh_upperShriek_obj`),
**Lemma 5.3, claim (3)** (`lem:quasi-perfect_bounded`,
`RelativelyQuasiPerfect.isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc`) and **Proposition
5.16** (`prop:ballard_quasi_perfect_involution`,
`RelativelyQuasiPerfect.isIso_bidualNu_of_isQuasiPerfect`).

## Implementation notes

### Proof

GL26's.  `E` is `f`-quasi-perfect (Lemma 5.7, the forward implication of Proposition 6.2) and
bounded (Remark 4.2 (1)).  By Lemma 2.22 there is an isomorphism `f^×𝒪_X ≅ f^!𝒪_X`; by Lemma 5.15,
`f^!𝒪_X`, hence `f^×𝒪_X`, lies in `D^+_coh(Y)` (`𝒪_X` is coherent on a Noetherian space: AxiomMath's
`isCoherent_structureSheaf`, Stacks 07UB).  Lemma 5.3 (claims (2) and (3)) gives
`R𝓗om(E, f^×𝒪_X) ∈ D^b_coh(Y)`, and Stacks 0A8A gives quasi-coherent cohomology for
`R𝓗om(R𝓗om(E, f^×𝒪_X), f^×𝒪_X)`.  Proposition 5.16 makes the canonical morphism `ν` of `D_qc(Y)`
invertible; under Lemma 2.11 it corresponds to the canonical morphism of `D(Y)`
(`isIso_qcReflexMap_iff`, `bidualNu_eq_qcReflexMap`, `FourierMukai/Reflexivity/QcBridge.lean`).  So
`E` is derived `f^×𝒪_X`-reflexive, hence derived `f^!𝒪_X`-reflexive (Lemma 8.3, last claim,
`isDerivedReflexive_iff_of_iso`).

### Formal statements

* `f^!` is `Duality.upperShriek c` for a Nagata compactification `c` of `f`; the statement is made
  for every `c` (it does not depend on `c`: `nonempty_upperShriek_iso`).  `f^!` is defined on
  `(Sp/S)_{Noeth,sep,fp}` (GL26 §2.4), so `f` is taken separated of finite presentation
  (`Duality.IsNoethSepFpHom`), as GL26's use of `f^!` requires.  This follows from `f` proper
  between Noetherian spaces: a proper morphism is separated and of finite type, and a morphism of
  finite type to a Noetherian space is of finite presentation.
* `𝒪_X` is `QuasiPerfectRest.structureQcObj X` (`𝒪_X[0]` in `D_qc(X)`).
* `D^+_coh` is `AlgebraicSpace.DplusCoh`.

### Results used

The proofs use the results named above and AxiomMath's theorems (those of Lemmas 2.11, 2.22, 5.3,
5.16, of Stacks 0A8A and 0CR4, and `Stacks.SheafOfModules.isCoherentOnSite_of_iso`,
`Stacks.SheafOfModules.isCoherentOnSite_zero`).

## References

* [GL26] Lemma 8.5.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07UB, 0A8A, 0CR4.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.Reflexivity

open FourierMukai.RelativelyPerfect

open FourierMukai.AlgebraicSpace FourierMukai.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Lemma 8.5 -/

section Lemma85

/-- **Lemma 8.5 for `f^×𝒪_X`** (`lem:involution_for_f_perfect`): an `f`-perfect pseudo-coherent `E`
is derived `f^×𝒪_X`-reflexive, when `f^×𝒪_X` lies in `D^+_coh(Y)` (Lemmas 5.3 and 5.7, Proposition
5.16). -/
theorem isDerivedReflexive_dualizingQc {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hf : IsNoethSepFpHom f) (hfp : IsProperHom f) {E : D B S hS Y}
    (hrp : RelativelyPerfect.IsRelativelyPerfect f E) (hpc : AlgebraicSpace.IsPseudoCoherent Y E)
    (hωt : DplusCoh Y (RelativelyQuasiPerfect.dualizingQc f hf.isQcqsHom).obj) :
    IsDerivedReflexive E (RelativelyQuasiPerfect.dualizingQc f hf.isQcqsHom).obj := by
  have hX := hf.noetherian_target
  have hY := hf.noetherian_source
  let ωt := RelativelyQuasiPerfect.dualizingQc f hf.isQcqsHom
  have hω : ωt = _ :=
    RelativelyQuasiPerfect.dualizingQc_eq_upperTimes_structureSheafQc f hf.isQcqsHom
  -- `E` (Lemma 5.7, Remark 4.2 (1))
  have hqp : IsQuasiPerfect f E := BaseChange.isQuasiPerfect_of_isRelativelyPerfect f hX hY hfp
      hpc hrp
  have hEb : IsBoundedPseudoCoherent E := isBoundedPseudoCoherent_iff.2
    ⟨(RelativelyPerfect.dbqc_of_isRelativelyPerfect f hrp).1, hpc⟩
  have hωqc : DplusQc Y ωt.obj := ⟨hωt.1, fun n ↦ (coh_iff.1 (hωt.2 n)).1⟩
  -- `R𝓗om(E, f^×𝒪_X) ∈ D^b_coh(Y)` (Lemma 5.3)
  have hDb : Dbqc Y (sheafHomObj E ωt.obj) := by
    rw [hω]
    exact RelativelyQuasiPerfect.dbqc_sheafHomObj_upperTimes_structureSheafQc f hf.isQcqsHom
      hX.1 hqp hpc
  have hDpc : AlgebraicSpace.IsPseudoCoherent Y (sheafHomObj E ωt.obj) := by
    have h : DplusCoh Y ωt.obj := hωt
    rw [hω] at h ⊢
    exact RelativelyQuasiPerfect.isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc f
      hf.isQcqsHom hX.1 hqp hpc hY h.2
  -- Proposition 5.16 and Lemma 2.11
  let adj := coheratorAdj Y hY.1 hY.2.1
  have hν := RelativelyQuasiPerfect.isIso_bidualNu_of_isQuasiPerfect f hf.isQcqsHom adj
    ⟨E, hqp.dqc⟩ hqp
  rw [bidualNu_eq_qcReflexMap] at hν
  have hDD : Dqc Y (sheafHomObj ((Dqc Y).ι.obj ((qcHom adj ⟨E, hqp.dqc⟩).obj ωt)) ωt.obj) :=
    sheafHomObj_mem_Dqc_of_isPseudoCoherent
      (isPseudoCoherent_of_iso (qcHomObjIso adj ⟨E, hqp.dqc⟩ ωt hDb.2).symm hDpc) hωqc
  have hδ : IsIso (reflexMap E ωt.obj) :=
    (isIso_qcReflexMap_iff adj ⟨E, hqp.dqc⟩ ωt hDb.2 hDD).1 hν
  exact ⟨hδ, hEb, isBoundedPseudoCoherent_iff.2 ⟨hDb.1, hDpc⟩⟩

/-- **Lemma 8.5** (`lem:involution_for_f_perfect`).  Let `f : Y ⟶ X` be a proper morphism of
Noetherian algebraic spaces, taken separated of finite presentation (`IsNoethSepFpHom`, which
follows; module docstring, "Rendering"), and `f = p ∘ j` a Nagata compactification defining `f^!`.
If `E` is an `f`-perfect pseudo-coherent complex on `Y`, then the canonical morphism
`E ⟶ R𝓗om(R𝓗om(E, f^!𝒪_X), f^!𝒪_X)` is an isomorphism; in fact `E` is derived `f^!𝒪_X`-reflexive.
Here `R𝓗om` is the derived sheaf Hom; the form with the internal Hom of `D_qc(Y)` is
`Reflexivity.isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect`.

Source statement: "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.  If
$E$ is an $f$-perfect pseudocoherent complex on $Y$, then there exists a canonical isomorphism
$E \to \mathbf{R}\mathcal{H}om(\mathbf{R}\mathcal{H}om(E, f^! \mathcal{O}_{X}), f^!
\mathcal{O}_{X})$.
In fact, $E$ is derived $f^! \mathcal{O}_{X}$-reflexive." -/
@[paper GL26
  "lem:involution_for_f_perfect" "for f separated of finite presentation, with the sheaf Hom"]
theorem isIso_reflexMap_and_isDerivedReflexive_upperShriek
    {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hf : IsNoethSepFpHom f)
    (hfp : IsProperHom f) (c : Duality.Compactification f) {E : D B S hS Y}
    (hrp : RelativelyPerfect.IsRelativelyPerfect f E) (hpc : AlgebraicSpace.IsPseudoCoherent Y E) :
    IsIso (reflexMap E ((upperShriek c hf.noetherian_target.1
        hf.noetherian_target.2.1).obj (IntegralTransform.structureQcObj X)).obj) ∧
      IsDerivedReflexive E ((upperShriek c hf.noetherian_target.1
        hf.noetherian_target.2.1).obj (IntegralTransform.structureQcObj X)).obj := by
  have hX := hf.noetherian_target
  -- `f^× ≅ f^!` (Lemma 2.22)
  obtain ⟨e⟩ := nonempty_upperTimes_iso_upperShriek_of_isProperHom
    hf hfp c
  let ωt := RelativelyQuasiPerfect.dualizingQc f hf.isQcqsHom
  let α : ωt.obj ≅ ((upperShriek c hX.1 hX.2.1).obj
      (IntegralTransform.structureQcObj X)).obj :=
    (Dqc Y).ι.mapIso (e.app (IntegralTransform.structureQcObj X))
  -- `f^×𝒪_X ∈ D^+_coh(Y)` (Lemma 5.15)
  have hωt : DplusCoh Y ωt.obj := dplusCoh_of_iso α.symm
    (FourierMukai.Duality.dplusCoh_upperShriek_obj hf c _ (structureQcObj_mem_dplusCoh hX))
  -- from `f^×𝒪_X` to `f^!𝒪_X`
  have h := IsDerivedReflexive.of_iso (isDerivedReflexive_dualizingQc hf hfp hrp hpc hωt) α
  exact ⟨h.isIso_reflexMap, h⟩

end Lemma85

end FourierMukai.Reflexivity
