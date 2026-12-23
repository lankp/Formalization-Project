/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.RelativelyQuasiPerfect.TensorPerfect
import FourierMukai.RelativelyQuasiPerfect.PushforwardInternalHom
import FourierMukai.RelativelyPerfect.Basic
import FourierMukai.WeakApproximability.AlgebraicSpace.HomVanishing
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.AffineGenerator
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DetectingBoundedAbove
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DetectingBoundedBelow

/-!
# GL26 Lemma 5.3 (`lem:quasi-perfect_bounded`), first two claims, over algebraic spaces

Guisado Villalgordo–Lank (GL26), §5 (`sec:quasi-perfect`), **Lemma 5.3**
(`lem:quasi-perfect_bounded`).  Let `f : Y ⟶ X` be a morphism of quasi-compact quasi-separated
algebraic spaces.

1. If `E` is `f`-quasi-perfect, so is `E ⊗^L Q` for every `Q ∈ Perf(Y)`
   (`isQuasiPerfect_tensorObj_of_perf`).
2. If moreover `E` is pseudo-coherent, then `ℝ𝓗om(E, f^× P) ∈ D^b_qc(Y)` for every `P ∈ D^b_qc(X)`
   (`dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE`; `dbqc_sheafHomObj_upperTimes_structureSheafQc` is
   the case `P = 𝒪_X`).
3. If moreover `f^× 𝒪_X` has coherent cohomology and `Y` is Noetherian, `ℝ𝓗om(E, f^× 𝒪_X)` is
   pseudo-coherent.  Proved in `FourierMukaiFull` (see "Claim (3)" below).

`ℝ𝓗om` is the derived sheaf Hom of `D(𝒪_Y)` (`sheafHomObj`, blackboard in GL26) and `f^×` the right
adjoint of `Rf_* : D_qc(Y) ⥤ D_qc(X)` (`upperTimes`, Stacks 0E55).

## Proof of (2)

Put `L = f^× P` and `M = ℝ𝓗om(E, L)`.

* `f^×` lowers lower bounds by a fixed amount (`upperTimes_isGE`, Stacks 0E56, proved here from the
  uniform bound of Stacks 08FA (2) exactly as AxiomMath proves it for its own right adjoint), so
  `L ∈ D^+_qc(Y)`, and `M ∈ D_qc(Y)` by Stacks 0A8A (`E` pseudo-coherent).
* For `Q ∈ D_qc(Y)` and `n ∈ ℤ`, tensor/hom, `Rf_* ⊣ f^×` and the compatibility of `⊗^L` and `Rf_*`
  with shifts give `Hom(Q[n], M) ≃ Hom((Rf_*(Q ⊗^L E))[n], P)` (`homEquiv_shift`).
* For `Q` compact (= perfect, Stacks 09M8), `K = Rf_*(Q ⊗^L E) ≅ Rf_*(E ⊗^L Q)` is perfect because
  `E` is `f`-quasi-perfect.  Hence `Hom(K[-i], P) = 0` for `i ≫ 0` (Stacks 09MB, `P` bounded above)
  and for `i ≪ 0` (`K` bounded above, `P` bounded below).
* Stacks 0GFH and 0GFI, (7) ⇒ (1): `M` is bounded above and below.

The argument (adjunction, then Stacks 0GFH and 0GFI) runs over every compact object of `D_qc(Y)` and
gives both bounds.  It does not use that pseudo-coherent objects are bounded above.

## Claim (3)

This is Stacks 0D0S (`ℝ𝓗om(D^-_coh, D^+_coh) ⊆ D^+_coh` on a locally Noetherian space).  AxiomMath
proves 0D0S only for the internal Hom *complex* of chosen models, in a raised module universe
(`AlgebraicGeometry.Space.derivedCategoryBPlus_isCoherentOnSite_sheafHomComplex`); its comparison
with `smallEtaleDerivedSheafHom` (`ℝ𝓗om` here) uses AxiomMath modules outside the
`FourierMukaiSpaces` closure (`FourierMukai/AlgebraicSpace/InternalHom/Coherence.lean`).  Claim (3)
is therefore proved in `FourierMukai/RelativelyQuasiPerfect/Discharge.lean`:
`isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc`, and
`dbCoh_sheafHomObj_upperTimes_structureSheafQc` for the parenthetical `ℝ𝓗om(E, f^× 𝒪_X) ∈
D^b_coh(Y)`.

## Rendering

* The hypothesis on `f` is `IsQcqsHom hZ f` (`Y` qcqs, `X` quasi-separated, `f` qcqs) together
  with `X` quasi-compact: exactly "morphism of qcqs algebraic spaces".
* `𝒪_X` is `𝒪_X[0] = (singleFunctor 0).obj (SheafOfModules.unit _)`, which lies in `D_qc(X)` by
  `AlgebraicGeometry.Space.qcohDerived_singleFunctor_structureModule`.
* GL26's first claim is stated for `E ∈ D_qc(Y)`; `IsQuasiPerfect` includes `E ∈ D_qc(Y)`.

## Assumptions

AxiomMath theorems only, as tagged inputs:
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom`;
`AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB`,
`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect`,
`AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject`,
`AlgebraicGeometry.Space.exists_isLE_of_isPerfect`,
`AlgebraicGeometry.Space.exists_isLE_derivedModulePushforward_obj`; from
`FourierMukai/RelativelyQuasiPerfect/TensorPerfect.lean`
`AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj`,
`AlgebraicGeometry.Space.exists_isLE_of_highHomVanishingOnCompact`,
`AlgebraicGeometry.Space.exists_isGE_of_lowHomVanishingOnCompact` (Stacks 0GFI),
`AlgebraicGeometry.Space.qcohDerived_truncLE`,
`AlgebraicGeometry.Space.qcohDerived_singleFunctor_structureModule`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.QuasiPerfect

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.LP26

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Claim (1) -/

/-- The associator `(A ⊗ P) ⊗ M ≅ A ⊗ (P ⊗ M)` of `⊗^L` (AxiomMath's `associatorGeneral`). -/
abbrev tensorAssocIso {X : AlgebraicSpaces B S hS} (A P M : D B S hS X) :
    tensorObj (tensorObj A P) M ≅ tensorObj A (tensorObj P M) :=
  (smallEtaleDerivedTensorProduct B S hS X).associatorGeneral A P M

/-- **Lemma 5.3**, first claim (`lem:quasi-perfect_bounded`): if `E` is `f`-quasi-perfect, then
`E ⊗^L Q` is `f`-quasi-perfect for every `Q ∈ Perf(Y)`.  For any morphism `f`. -/
@[paper GL26 "lem:quasi-perfect_bounded" "(first claim)"]
theorem isQuasiPerfect_tensorObj_of_perf
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) {E Q : D B S hS Y}
    (hE : IsQuasiPerfect f E) (hQ : Perf Y Q) : IsQuasiPerfect f (tensorObj E Q) :=
  ⟨AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor Y E Q hE.1
    (AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB Y Q hQ), fun P hP =>
    RingedSite.IsPerfect.of_iso _ (hE.2 _ (perf_tensorObj hQ hP))
      ((push f).mapIso (tensorAssocIso E Q P).symm)⟩

/-! ### `f^×` and lower bounds (Stacks 0E56) -/

variable (hZ : B.Contains (⊤_ Scheme.{u}))

variable {hZ} in
/-- **Stacks 0E56** for `f^×`: for `f` as in Stacks 0E55 with quasi-compact target, there is `N`
such that `f^×` sends `D_qc(X) ∩ D^{≥ c}` into `D^{≥ c - N}`.  The proof is AxiomMath's
(`isGE_quasicoherentDerivedRightAdjoint_obj`, for its own right adjoint), run for `upperTimes`:
for `d = c - N - 1`, `Rf_*(τ_{≤ d} f^× K) ∈ D^{≤ c - 1}` (Stacks 08FA (2)), so the truncation map
`τ_{≤ d} f^× K ⟶ f^× K` is adjoint to a morphism into `K ∈ D^{≥ c}`, hence zero. -/
theorem upperTimes_isGE {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) :
    ∃ N : ℤ, ∀ (K : (Dqc X).FullSubcategory) (c : ℤ), K.obj.IsGE c →
      ((upperTimes f hf).obj K).obj.IsGE (c - N) := by
  obtain ⟨N, hN⟩ := AlgebraicGeometry.Space.exists_isLE_derivedModulePushforward_obj f hf.qc hf.qs
    hXqc
  refine ⟨N, fun K c hK => ?_⟩
  let a := upperTimes f hf
  let adj := upperTimesAdj f hf
  obtain ⟨d, hd⟩ : ∃ d : ℤ, c - N = d + 1 := ⟨c - N - 1, by omega⟩
  let T : (Dqc Y).FullSubcategory :=
    ⟨(DerivedCategory.TStructure.t.truncLE d).obj (a.obj K).obj,
      Space.qcohDerived_truncLE (X := Y.1) (hX := Y.2) _ d (a.obj K).property⟩
  have hT : DerivedCategory.TStructure.t.IsLE T.obj d := by dsimp only [T]; infer_instance
  have hRLE : ((push f).obj T.obj).IsLE (d + N) := hN T.obj T.property d hT
  have hzero : ∀ g₁ g₂ : (pushQc f hf.qc hf.qs).obj T ⟶ K, g₁ = g₂ := by
    intro g₁ g₂
    refine ObjectProperty.hom_ext _ ?_
    rw [DerivedCategory.TStructure.t.zero_of_isLE_of_isGE g₁.hom (d + N) c (by omega) hRLE hK,
      DerivedCategory.TStructure.t.zero_of_isLE_of_isGE g₂.hom (d + N) c (by omega) hRLE hK]
  have hsub : ∀ g₁ g₂ : T ⟶ a.obj K, g₁ = g₂ := fun g₁ g₂ =>
    (adj.homEquiv T K).symm.injective (hzero _ _)
  have hι : (DerivedCategory.TStructure.t.truncLTι (d + 1)).app (a.obj K).obj = 0 :=
    congrArg InducedCategory.Hom.hom
      (hsub (ObjectProperty.homMk
        ((DerivedCategory.TStructure.t.truncLEι d).app (a.obj K).obj))
        (ObjectProperty.homMk 0))
  rw [hd]
  refine (DerivedCategory.TStructure.t.isGE_iff_orthogonal d (d + 1) rfl _).2 fun Z g _ => ?_
  rw [← DerivedCategory.TStructure.t.liftTruncLT_ι g d (d + 1) rfl, hι, comp_zero]

/-! ### The Hom computation -/

section HomComputation

variable {hZ} in
/-- `Hom(Q[n], ℝ𝓗om(E, f^× P)) ≃ Hom((Rf_*(Q ⊗^L E))[n], P)` for `Q, E ∈ D_qc(Y)`: tensor/hom
(Stacks 08J8), `Rf_* ⊣ f^×` on `D_qc`, and the compatibility of `- ⊗^L E` and of `Rf_*` with
shifts. -/
def homEquivShift {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {E : D B S hS Y} (hE : Dqc Y E) {Q : D B S hS Y} (hQ : Dqc Y Q) (n : ℤ)
    (P : (Dqc X).FullSubcategory) :
    (Q⟦n⟧ ⟶ sheafHomObj E ((upperTimes f hf).obj P).obj) ≃
      (((push f).obj (tensorObj Q E))⟦n⟧ ⟶ P.obj) :=
  let T : (Dqc Y).FullSubcategory :=
    ⟨tensorObj (Q⟦n⟧) E, AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor Y _ _
      (qcohDerived_shift Y hQ n) hE⟩
  letI : ((tensor Y).flip.obj E).CommShift ℤ :=
    (smallEtaleDerivedTensorProduct B S hS Y).commShift_left E
  letI : (push f).CommShift ℤ := (pullPushAdj f).rightAdjointCommShift ℤ
  ((tensorSheafHomAdj E).homEquiv (Q⟦n⟧) _).symm.trans <|
    ((Dqc Y).fullyFaithfulι.homEquiv (X := T)).symm.trans <|
      ((upperTimesAdj f hf).homEquiv T P).symm.trans <|
        (Dqc X).fullyFaithfulι.homEquiv.trans <|
          Iso.homCongr
            ((push f).mapIso ((((tensor Y).flip.obj E).commShiftIso n).app Q) ≪≫
              ((push f).commShiftIso n).app (tensorObj Q E))
            (Iso.refl P.obj)

end HomComputation

/-! ### Claim (2) -/

variable {hZ} in
/-- **Lemma 5.3**, second claim (`lem:quasi-perfect_bounded`), for `f^× P` with `P ∈ D^b_qc(X)`: let
`f : Y ⟶ X` be a morphism of qcqs algebraic spaces (`IsQcqsHom hZ f`, `X` quasi-compact), `E`
`f`-quasi-perfect and pseudo-coherent, and `P ∈ D_qc(X)` bounded.  Then
`ℝ𝓗om(E, f^× P) ∈ D^b_qc(Y)`.  As stated in GL26; `dbqc_sheafHomObj_upperTimes_structureSheafQc` is
the case `P = 𝒪_X`.  Bounded below by Stacks 0GFI
(`AlgebraicGeometry.Space.exists_isGE_of_lowHomVanishingOnCompact`).

Source statement: "Moreover, if $E$ is $f$-quasi-perfect and pseudocoherent, then
$\mathbb{R}\mathcal{H}om(E, f^\times P) \in D^b_{qc}(Y)$ for all $P \in D^b_{qc}(X)$." -/
@[paper GL26 "lem:quasi-perfect_bounded" "(second claim)"]
theorem dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom hZ f) (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y}
    (hE : IsQuasiPerfect f E) (hpc : IsPseudoCoherent Y E) (P : (Dqc X).FullSubcategory)
    {a b : ℤ} (haP : P.obj.IsGE a) (hbP : P.obj.IsLE b) :
    Dbqc Y (sheafHomObj E ((upperTimes f hf).obj P).obj) := by
  set L := ((upperTimes f hf).obj P).obj with hL
  -- `L ∈ D^+_qc(Y)` (Stacks 0E56), so `M ∈ D_qc(Y)` (Stacks 0A8A).
  obtain ⟨N, hN⟩ := upperTimes_isGE f hf hXqc
  have hLge : L.IsGE (a - N) := hN P a haP
  have hLplus : DplusQc Y L :=
    ⟨⟨a - N, fun i hi => DerivedCategory.isZero_of_isGE L (a - N) i hi⟩,
      ((upperTimes f hf).obj P).property⟩
  have hM : Dqc Y (sheafHomObj E L) := sheafHomObj_mem_Dqc_of_isPseudoCoherent hpc hLplus
  let M : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 := ⟨sheafHomObj E L, hM⟩
  -- For a compact `Q ∈ D_qc(Y)`, `K = Rf_*(Q ⊗ E)` is perfect, compact and bounded above.
  have hK : ∀ Q : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2, IsCompactObject.{u} Q →
      Perf X ((push f).obj (tensorObj Q.obj E)) := fun Q hQ =>
    RingedSite.IsPerfect.of_iso _
      (hE.2 Q.obj ((AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Y hf.srcQc hf.srcQs Q).1
        hQ))
      ((push f).mapIso (((tensorBraiding Y).app E).app Q.obj))
  -- `Hom(Q[-i], M) ≃ Hom(K[-i], P)`.
  have hsub : ∀ (Q : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) (i : ℤ),
      Subsingleton (((push f).obj (tensorObj Q.obj E))⟦-i⟧ ⟶ P.obj) →
        Subsingleton (Q.obj⟦-i⟧ ⟶ M.obj) := fun Q i h =>
    (homEquivShift f hf hE.1 Q.property (-i) P).subsingleton_congr.2 h
  refine ⟨⟨?_, ?_⟩, hM⟩
  · -- bounded below: Stacks 0GFI.
    obtain ⟨a', ha'⟩ := Space.exists_isGE_of_lowHomVanishingOnCompact Y hf.srcQc hf.srcQs M
      fun Q hQ => by
        obtain ⟨m, hm⟩ := AlgebraicGeometry.Space.exists_isLE_of_isPerfect hXqc _ (hK Q hQ)
        have : DerivedCategory.TStructure.t.IsLE ((push f).obj (tensorObj Q.obj E)) m := hm
        refine ⟨a - m - 1, fun i hi => hsub Q i ?_⟩
        refine ⟨fun g₁ g₂ => ?_⟩
        have : (((push f).obj (tensorObj Q.obj E))⟦-i⟧).IsLE (m + i) :=
          DerivedCategory.TStructure.t.isLE_shift _ m (-i) (m + i) (by omega)
        rw [DerivedCategory.TStructure.t.zero_of_isLE_of_isGE g₁ (m + i) a (by omega) this haP,
          DerivedCategory.TStructure.t.zero_of_isLE_of_isGE g₂ (m + i) a (by omega) this haP]
    exact ⟨a', fun i hi => DerivedCategory.isZero_of_isGE _ a' i hi (hX := ha')⟩
  · -- bounded above: Stacks 0GFH.
    obtain ⟨a', ha'⟩ := Space.exists_isLE_of_highHomVanishingOnCompact Y hf.srcQc hf.srcQs M fun Q
      hQ => by
      let K : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 :=
        ⟨(push f).obj (tensorObj Q.obj E),
          AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB X _ (hK Q hQ)⟩
      have hKc : IsCompactObject.{u} K := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X
        hXqc hf.tgtQs K).2 (hK Q hQ)
      obtain ⟨N₀, hN₀⟩ := AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject X hXqc
        hf.tgtQs K hKc
      refine ⟨b + N₀, fun i hi => hsub Q i ?_⟩
      refine ((shiftEquiv' (D B S hS X) (-i) i (by omega)).toAdjunction.homEquiv
        K.obj P.obj).subsingleton_congr.2 ⟨fun g₁ g₂ => ?_⟩
      have := hbP
      have : (P.obj⟦i⟧).IsLE (b - i) :=
        DerivedCategory.TStructure.t.isLE_shift _ b i (b - i) (by omega)
      have hle : (P.obj⟦i⟧).IsLE (-N₀) :=
        DerivedCategory.TStructure.t.isLE_of_le _ (b - i) (-N₀) (by omega)
      rw [hN₀ _ (qcohDerived_shift X P.property i) hle g₁,
        hN₀ _ (qcohDerived_shift X P.property i) hle g₂]
    exact ⟨a', fun i hi => DerivedCategory.isZero_of_isLE _ a' i hi (hX := ha')⟩

/-- **`𝒪_X` as an object of `D_qc(X)`**: `𝒪_X[0]`, from
`AlgebraicGeometry.Space.qcohDerived_singleFunctor_structureModule`. -/
def structureSheafQc (X : AlgebraicSpaces B S hS) :
    (Dqc X).FullSubcategory :=
  ⟨(DerivedCategory.singleFunctor _ 0).obj
      (SheafOfModules.unit
        (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)),
    Space.qcohDerived_singleFunctor_structureModule (X := X.1) (hX := X.2)⟩

variable {hZ} in
/-- **Lemma 5.3**, second claim (`lem:quasi-perfect_bounded`), the case `P = 𝒪_X`: let `f : Y ⟶ X`
be a morphism of quasi-compact quasi-separated algebraic spaces (`IsQcqsHom hZ f`, `X`
quasi-compact).  If `E` is `f`-quasi-perfect and pseudo-coherent, then
`ℝ𝓗om(E, f^× 𝒪_X) ∈ D^b_qc(Y)`.  GL26's statement (any `P ∈ D^b_qc(X)`) is
`dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE`. -/
theorem dbqc_sheafHomObj_upperTimes_structureSheafQc {Y X :
    AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsQcqsHom hZ f) (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y}
    (hE : IsQuasiPerfect f E) (hpc : IsPseudoCoherent Y E) :
    Dbqc Y (sheafHomObj E ((upperTimes f hf).obj (structureSheafQc X)).obj) :=
  dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE f hf hXqc hE hpc (structureSheafQc X)
    (a := 0) (b := 0) (DerivedCategory.instIsGEObjSingleFunctor _ _)
    (DerivedCategory.instIsLEObjSingleFunctor _ _)

end RelativeFM.Spaces.QuasiPerfect
