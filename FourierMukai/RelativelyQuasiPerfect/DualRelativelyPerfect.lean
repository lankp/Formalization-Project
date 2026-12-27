/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.InternalHom.Currying
public import FourierMukai.Perfectness.Characterization
public import FourierMukai.RelativelyQuasiPerfect.Bounded
public import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.BoxProduct
public import FourierMukai.RelativelyQuasiPerfect.PushforwardInternalHom
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedPushforwardPullbackTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DetectingBoundedBelow

/-!
# GL26 Lemma 5.10: `R𝓗om(E, f^× P)` is `f`-quasi-perfect

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`).

## Main results

* **Lemma 5.10** (`lem:Ballard_relative_perf_implies_dual_is_such`): let `f : Y ⟶ X` be a morphism
  of quasi-compact quasi-separated algebraic spaces and `E` an `f`-quasi-perfect pseudo-coherent
  complex on `Y`.  Then `R𝓗om(E, f^× P)` is `f`-quasi-perfect for every `P ∈ Perf(X)`
  (`isQuasiPerfect_sheafHomObj_upperTimes_of_perf`).  This is the form for the derived sheaf Hom;
  the one for the internal Hom `𝐑𝓗om` of `D_qc(Y)` is `isQuasiPerfect_qcHom_upperTimes`
  (`DualQuasiPerfect.lean`).
* `perf_push_sheafHomObj_upperTimes`: the step on which it rests, `Rf_* R𝓗om(M, f^× P)` is perfect
  for `M ∈ D_qc(Y)` pseudo-coherent with `Rf_* M` perfect and `P ∈ Perf(X)`.

## Implementation notes

### Proof

`f^× P ∈ D^+_qc(Y)` (Stacks 0E56; `P` is bounded below, a perfect object on a quasi-compact space),
so `R𝓗om(E, f^× P) ∈ D_qc(Y)` (Stacks 0A8A).  For `Q ∈ Perf(Y)`:

`R𝓗om(E, f^× P) ⊗^L Q ≅ R𝓗om(Q^∨, R𝓗om(E, f^× P))` (08JJ, `Q^∨∨ ≅ Q`)
`≅ R𝓗om(Q^∨ ⊗^L E, f^× P)` (08J9, `sheafHomCurryIso`),

and `Q^∨ ⊗^L E` is pseudo-coherent (Stacks 09J9), so this is the `D_qc` internal Hom
`𝐑𝓗om(Q^∨ ⊗^L E, f^× P)` (Lemma 2.11).  By Lemma 5.9,
`Rf_* 𝐑𝓗om(Q^∨ ⊗^L E, f^× P) ≅ 𝐑𝓗om(Rf_*(Q^∨ ⊗^L E), P)`, and `Rf_*(Q^∨ ⊗^L E)` is perfect
(`E` is `f`-quasi-perfect, `Q^∨` perfect), so the right side is `R𝓗om` of two perfect objects
(Lemma 2.11 again), `≅ P ⊗^L Rf_*(Q^∨ ⊗^L E)^∨` (08JJ), perfect (09JB).

### Formal statements

`R𝓗om(E, f^× P)` is the derived sheaf Hom `sheafHomObj E (f^× P)` (GL26 identifies it with the
`D_qc` internal Hom by Lemma 2.11, as here).  `f^×` is `Duality.upperTimes`; `f` satisfies the
hypotheses of Stacks 0E55 (`IsQcqsHom`) and `X` is quasi-compact; the coherators of `X` and `Y`
(Stacks 0CR4) enter only through Lemmas 2.11 and 5.9.

The proofs use AxiomMath's
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward`,
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`,
`AlgebraicGeometry.Space.isLeftAdjoint_ι_qcohDerived`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom`,
`AlgebraicGeometry.Space.exists_isLE_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.qcohDerived_truncLE` (0E56),
`AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB`,
`AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj`,
`AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedTensor_of_isPerfect`,
`AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect`.

## References

* [GL26] Lemma 5.10.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 09J9, 0A8A, 0CR4, 0E55, 0E56.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.RelativelyQuasiPerfect

open FourierMukai.AlgebraicSpace FourierMukai.RelativelyPerfect

open FourierMukai.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Lemma 5.10 -/

/-- A perfect object on a quasi-compact space is bounded below: `P ≅ P ⊗^L 𝒪` and `P ⊗^L -` shifts
lower bounds by a constant
(`AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedTensor_of_isPerfect`). -/
theorem exists_isGE_of_perf {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    {P : D B S hS X} (hP : Perf X P) : ∃ a : ℤ, P.IsGE a := by
  obtain ⟨c, hc⟩ := AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedTensor_of_isPerfect hXqc P
    hP
  have h0 : (structureDerived X).IsGE 0 :=
    inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj _).IsGE 0)
  have h : (tensorObj P (structureDerived X)).IsGE (0 + c) := hc (structureDerived X) 0 h0
  refine ⟨0 + c, (DerivedCategory.isGE_iff P (0 + c)).2 fun i hi ↦ ?_⟩
  exact (DerivedCategory.isZero_of_isGE _ (0 + c) i hi (hX := h)).of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso
      ((smallEtaleDerivedTensorProduct B S hS X).unitIso P).symm)

/-- **`f^× P ∈ D^+_qc(Y)` for `P` perfect** (Stacks 0E56): `P` is bounded below
(`exists_isGE_of_perf`) and `f^×` shifts lower bounds by a constant
(`RelativelyQuasiPerfect.upperTimes_isGE`), for `f` as in Stacks 0E55 with quasi-compact target. -/
theorem dplusQc_upperTimes_obj_of_perf {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1) (P : (Dqc X).FullSubcategory)
    (hP : Perf X P.obj) : DplusQc Y ((upperTimes f hf).obj P).obj := by
  obtain ⟨N, hN⟩ := upperTimes_isGE f hf hXqc
  obtain ⟨a, ha⟩ := exists_isGE_of_perf hXqc hP
  exact ⟨⟨a - N, fun i hi ↦ DerivedCategory.isZero_of_isGE _ (a - N) i hi (hX := hN P a ha)⟩,
    ((upperTimes f hf).obj P).property⟩

/-- **Duality for an object with perfect pushforward**: let `f : Y ⟶ X` be a morphism of
quasi-compact quasi-separated algebraic spaces and `M ∈ D_qc(Y)` pseudo-coherent with `Rf_* M`
perfect.  Then `Rf_* R𝓗om(M, f^× P) ≅ R𝓗om(Rf_* M, P)` is perfect for every `P ∈ Perf(X)`. -/
theorem perf_push_sheafHomObj_upperTimes {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1) (M : (Dqc Y).FullSubcategory)
    (hMpc : AlgebraicSpace.IsPseudoCoherent Y M.obj) (hM : Perf X ((push f).obj M.obj))
    (P : (Dqc X).FullSubcategory) (hP : Perf X P.obj) :
    Perf X ((push f).obj (sheafHomObj M.obj ((upperTimes f hf).obj P).obj)) := by
  let adjX := coheratorAdj X hXqc hf.tgtQs
  let adjY := coheratorAdj Y hf.srcQc hf.srcQs
  let K : (Dqc X).FullSubcategory := (pushQc f hf.qc hf.qs).obj M
  have e₁ : (Dqc Y).ι.obj ((qcHom adjY M).obj ((upperTimes f hf).obj P)) ≅
      sheafHomObj M.obj ((upperTimes f hf).obj P).obj :=
    tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent adjY M (tensorQcRightQcHomAdj adjY M)
      hMpc ((upperTimes f hf).obj P) (dplusQc_upperTimes_obj_of_perf f hf hXqc P hP)
  have e₂ := (Dqc X).ι.mapIso (pushQcQcHomUpperTimesIsoApp f hf adjX adjY M P)
  have e₃ : (Dqc X).ι.obj ((qcHom adjX K).obj P) ≅ sheafHomObj K.obj P.obj :=
    tensorQcRightAdjointObjIsoSheafHomObjOfDqc adjX K (tensorQcRightQcHomAdj adjX K) P
      (sheafHomObj_mem_Dqc_of_perfect hM P.property)
  have hfin : Perf X (sheafHomObj K.obj P.obj) :=
    RingedSite.IsPerfect.of_iso _ (perf_tensorObj hP (perf_dual hM))
      ((sheafHomIsoTensorDualRight K.obj hM).app P.obj).symm
  exact RingedSite.IsPerfect.of_iso _ hfin (e₃.symm ≪≫ e₂.symm ≪≫ (push f).mapIso e₁)

/-- **Lemma 5.10** (`lem:Ballard_relative_perf_implies_dual_is_such`): let `f : Y ⟶ X` be a
morphism of quasi-compact quasi-separated algebraic spaces (`IsQcqsHom f`, `X`
quasi-compact) and `E` an `f`-quasi-perfect pseudo-coherent complex on `Y`.  Then
`R𝓗om(E, f^× P)` is `f`-quasi-perfect for every `P ∈ Perf(X)`. -/
@[paper GL26 "lem:Ballard_relative_perf_implies_dual_is_such" "for the derived sheaf Hom"]
theorem isQuasiPerfect_sheafHomObj_upperTimes_of_perf {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y} (hE : IsQuasiPerfect f E)
    (hpc : AlgebraicSpace.IsPseudoCoherent Y E) (P : (Dqc X).FullSubcategory) (hP : Perf X P.obj) :
    IsQuasiPerfect f (sheafHomObj E ((upperTimes f hf).obj P).obj) := by
  set L := ((upperTimes f hf).obj P).obj with hLdef
  -- `f^× P ∈ D^+_qc(Y)`
  have hLplus : DplusQc Y L :=
    dplusQc_upperTimes_obj_of_perf f hf hXqc P hP
  refine isQuasiPerfect_iff.2 ⟨sheafHomObj_mem_Dqc_of_isPseudoCoherent hpc hLplus,
    fun Q hQ ↦ ?_⟩
  -- `M = Q^∨ ⊗^L E ∈ D_qc(Y)`, pseudo-coherent, with `Rf_* M` perfect
  have hQd : Perf Y (dual Q) := perf_dual hQ
  let M : (Dqc Y).FullSubcategory := ⟨tensorObj (dual Q) E,
    AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor Y _ E
      (AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB Y _ hQd) hE.dqc⟩
  have hMpc : AlgebraicSpace.IsPseudoCoherent Y M.obj :=
    Space.isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect _ E hQd hpc
  have hK : Perf X ((push f).obj M.obj) :=
    RingedSite.IsPerfect.of_iso _ (hE.perf_push_tensorObj hQd)
      ((push f).mapIso (((tensorBraiding Y).app E).app (dual Q)))
  have e : (push f).obj (tensorObj (sheafHomObj E L) Q) ≅ (push f).obj (sheafHomObj M.obj L) :=
    (push f).mapIso (((sheafHomDualIsoTensorRight Q hQ).app _).symm ≪≫
      (sheafHomCurryIso (dual Q) E).app L)
  exact RingedSite.IsPerfect.of_iso _
    (perf_push_sheafHomObj_upperTimes f hf hXqc M hMpc hK P hP) e.symm

end FourierMukai.RelativelyQuasiPerfect
