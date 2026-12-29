/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineGenerator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BoundedAboveCriterion
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.CoheratorIndependence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Coherence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Qcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherent.SheafHomBoundedBelow
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.HomVanishing
public import TopicsForDerivedCategoriesInGeometry.Duality.Basic
public import TopicsForDerivedCategoriesInGeometry.Duality.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.CubeIsomorphisms
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Basic
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.PushforwardInternalHom
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.TensorPerfect

/-!
# GL26 Lemma 5.3 (`lem:quasi-perfect_bounded`), over algebraic spaces

Guisado Villalgordo–Lank (GL26), §5 (`sec:quasi-perfect`), **Lemma 5.3**
(`lem:quasi-perfect_bounded`).  Let `f : Y ⟶ X` be a morphism of quasi-compact quasi-separated
algebraic spaces.

1. If `E` is `f`-quasi-perfect, so is `E ⊗^L Q` for every `Q ∈ Perf(Y)`
   (`isQuasiPerfect_tensorObj_of_perf`).
2. If moreover `E` is pseudo-coherent, then `ℝ𝓗om(E, f^× P) ∈ D^b_qc(Y)` for every `P ∈ D^b_qc(X)`
   (`dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE`; `dbqc_sheafHomObj_upperTimes_structureQcObj` is
   the case `P = 𝒪_X`).
3. If moreover `f^× 𝒪_X` has coherent cohomology and `Y` is Noetherian, `ℝ𝓗om(E, f^× 𝒪_X)` is
   pseudo-coherent.  See "Claim (3)" below.

`ℝ𝓗om` is the derived sheaf Hom of `D(𝒪_Y)` (`sheafHomObj`, blackboard in GL26) and `f^×` the right
adjoint of `Rf_* : D_qc(Y) ⥤ D_qc(X)` (`upperTimes`, Stacks 0E55).

## Main results

* `DCAG.RelativelyQuasiPerfect.isQuasiPerfect_tensorObj_of_perf`: Lemma 5.3: first claim
  (`lem:quasi-perfect_bounded`): if `E` is `f`-quasi-perfect, then `E ⊗^L Q` is `f`-quasi-perfect
  for every `Q ∈ Perf(Y)`.
* `DCAG.RelativelyQuasiPerfect.dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE`: Lemma 5.3:
  second claim (`lem:quasi-perfect_bounded`), for `f^× P` with `P ∈ D^b_qc(X)`: let `f : Y ⟶ X` be a
  morphism of qcqs algebraic spaces (`IsQcqsHom f`, `X` quasi-compact), `E` `f`-quasi-perfect and
  pseudo-coherent, and `P ∈ D_qc(X)` bounded; then `ℝ𝓗om(E, f^× P) ∈ D^b_qc(Y)`.
* `DCAG.RelativelyQuasiPerfect.dbCoh_sheafHomObj_upperTimes_structureQcObj`: Lemma 5.3
  (`lem:quasi-perfect_bounded`): third claim with its parenthetical: under the hypotheses of
  `isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj`, `ℝ𝓗om(E, f^× 𝒪_X) ∈ D^b_coh(Y)`
  (claims (2) and (3)).

## Implementation notes

The proof uses AxiomMath's `tfae_isLE_of_isPerfect_generator` (Stacks 0GFH).

### Claim (3)

This is Stacks 0D0S (`ℝ𝓗om(D^-_coh, D^+_coh) ⊆ D^+_coh` on a locally Noetherian space).  AxiomMath's
form, for the internal Hom *complex*
(`AlgebraicGeometry.Space.derivedCategoryBPlus_isCoherentOnSite_sheafHomComplex`), is compared with
`ℝ𝓗om` in
`AlgebraicSpace/DerivedCategoriesOfSpaces/InternalHom/Coherence.lean`.  Claim (3) is
`isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj`, and
`dbCoh_sheafHomObj_upperTimes_structureQcObj` for the parenthetical
`ℝ𝓗om(E, f^× 𝒪_X) ∈ D^b_coh(Y)`.

### Formal statements

* The hypothesis on `f` is `IsQcqsHom f` (`Y` qcqs, `X` quasi-separated, `f` qcqs) together
  with `X` quasi-compact: exactly "morphism of qcqs algebraic spaces".
* `𝒪_X` is `𝒪_X[0] = (singleFunctor 0).obj (SheafOfModules.unit _)`, which lies in `D_qc(X)` by
  `AlgebraicGeometry.Space.qcohDerived_singleFunctor_structureModule`.
* GL26's first claim is stated for `E ∈ D_qc(Y)`; `IsQuasiPerfect` includes `E ∈ D_qc(Y)`.

## References

* [GL26] Lemma 5.3.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04LX, 08FA, 08IK, 08J8, 08JB, 0A6H,
  0A8A, 0D0S, 0E55, 0E56, 0GFH.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.RelativelyQuasiPerfect

open DCAG.AlgebraicSpace DCAG.RelativelyPerfect

open DCAG.Duality DCAG.WeakApproximability
open DCAG.IntegralTransform (structureQcObj)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Claim (1) -/

/-- The associator `(A ⊗ P) ⊗ M ≅ A ⊗ (P ⊗ M)` of `⊗^L` (AxiomMath's `associatorGeneral`). -/
def tensorAssocIso {X : AlgebraicSpaces B S hS} (A P M : D B S hS X) :
    tensorObj (tensorObj A P) M ≅ tensorObj A (tensorObj P M) :=
  (smallEtaleDerivedTensorProduct B S hS X).associatorGeneral A P M

/-- **Lemma 5.3**, first claim (`lem:quasi-perfect_bounded`): if `E` is `f`-quasi-perfect, then
`E ⊗^L Q` is `f`-quasi-perfect for every `Q ∈ Perf(Y)`.  For any morphism `f`.

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces. If $E$ is $f$-quasi-perfect, then $E\otimes^{\mathbf{L}} Q$ is $f$-quasi-perfect for all
$Q\in \operatorname{Perf}(Y)$. -/
@[paper GL26 "lem:quasi-perfect_bounded" "(first claim)"]
theorem isQuasiPerfect_tensorObj_of_perf
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) {E Q : D B S hS Y}
    (hE : IsQuasiPerfect f E) (hQ : Perf Y Q) : IsQuasiPerfect f (tensorObj E Q) :=
  isQuasiPerfect_iff.2 ⟨AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor Y E Q hE.dqc
    (AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB Y Q hQ), fun P hP ↦
    RingedSite.IsPerfect.of_iso _ (hE.perf_push_tensorObj (perf_tensorObj hQ hP))
      ((push f).mapIso (tensorAssocIso E Q P).symm)⟩

/-! ### `f^×` and lower bounds (Stacks 0E56) -/

/-- **Stacks 0E56** for `f^×`: for `f` as in Stacks 0E55 with quasi-compact target, there is `N`
such that `f^×` sends `D_qc(X) ∩ D^{≥ c}` into `D^{≥ c - N}`.  AxiomMath's
`isGE_quasicoherentDerivedRightAdjoint_obj` is the statement for its own right adjoint. -/
theorem upperTimes_isGE {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) :
    ∃ N : ℤ, ∀ (K : (Dqc X).FullSubcategory) (c : ℤ), K.obj.IsGE c →
      ((upperTimes f hf).obj K).obj.IsGE (c - N) := by
  obtain ⟨N, hN⟩ := AlgebraicGeometry.Space.exists_isLE_derivedModulePushforward_obj f hf.qc hf.qs
    hXqc
  refine ⟨N, fun K c hK ↦ ?_⟩
  let a := upperTimes f hf
  let adj := upperTimesAdj f hf
  obtain ⟨d, hd⟩ : ∃ d : ℤ, c - N = d + 1 := ⟨c - N - 1, by lia⟩
  let T : (Dqc Y).FullSubcategory :=
    ⟨(DerivedCategory.TStructure.t.truncLE d).obj (a.obj K).obj,
      Space.qcohDerived_truncLE (X := Y.1) (hX := Y.2) _ d (a.obj K).property⟩
  have hT : DerivedCategory.TStructure.t.IsLE T.obj d := by dsimp only [T]; infer_instance
  have hRLE : ((push f).obj T.obj).IsLE (d + N) := hN T.obj T.property d hT
  have hzero : ∀ g₁ g₂ : (pushQc f hf.qc hf.qs).obj T ⟶ K, g₁ = g₂ := by
    intro g₁ g₂
    refine ObjectProperty.hom_ext _ ?_
    rw [DerivedCategory.TStructure.t.zero_of_isLE_of_isGE g₁.hom (d + N) c (by lia) hRLE hK,
      DerivedCategory.TStructure.t.zero_of_isLE_of_isGE g₂.hom (d + N) c (by lia) hRLE hK]
  have hsub : ∀ g₁ g₂ : T ⟶ a.obj K, g₁ = g₂ := fun g₁ g₂ ↦
    (adj.homEquiv T K).symm.injective (hzero _ _)
  have hι : (DerivedCategory.TStructure.t.truncLTι (d + 1)).app (a.obj K).obj = 0 :=
    congrArg InducedCategory.Hom.hom
      (hsub (ObjectProperty.homMk
        ((DerivedCategory.TStructure.t.truncLEι d).app (a.obj K).obj))
        (ObjectProperty.homMk 0))
  rw [hd]
  refine (DerivedCategory.TStructure.t.isGE_iff_orthogonal d (d + 1) rfl _).2 fun Z g _ ↦ ?_
  rw [← DerivedCategory.TStructure.t.liftTruncLT_ι g d (d + 1) rfl, hι, comp_zero]

/-! ### The Hom computation -/

section HomComputation

/-- `Hom(P[n], f^×F) ≃ Hom((Rf_*P)[n], F)` for `P ∈ D_qc(Y)` and `F ∈ D_qc(X)`: the adjunction
`Rf_* ⊣ f^×` on `D_qc`, and the compatibility of `Rf_*` with shifts. -/
def homEquivUpperTimesShift {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsQcqsHom f) {P : D B S hS Y} (hP : Dqc Y P) (n : ℤ)
    (F : (Dqc X).FullSubcategory) :
    (P⟦n⟧ ⟶ ((upperTimes f hf).obj F).obj) ≃ (((push f).obj P)⟦n⟧ ⟶ F.obj) :=
  let T : (Dqc Y).FullSubcategory := ⟨P⟦n⟧, WeakApproximability.qcohDerived_shift Y hP n⟩
  letI : (push f).CommShift ℤ := (pullPushAdj f).rightAdjointCommShift ℤ
  ((Dqc Y).fullyFaithfulι.homEquiv (X := T)).symm.trans <|
    ((upperTimesAdj f hf).homEquiv T F).symm.trans <|
      (Dqc X).fullyFaithfulι.homEquiv.trans <|
        Iso.homCongr (((push f).commShiftIso n).app P) (Iso.refl F.obj)

/-- `Hom(Q[n], ℝ𝓗om(E, f^× P)) ≃ Hom((Rf_*(Q ⊗^L E))[n], P)` for `Q, E ∈ D_qc(Y)`: tensor/hom
(Stacks 08J8), `Rf_* ⊣ f^×` on `D_qc`, and the compatibility of `- ⊗^L E` and of `Rf_*` with
shifts. -/
def homEquivShift {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    {E : D B S hS Y} (hE : Dqc Y E) {Q : D B S hS Y} (hQ : Dqc Y Q) (n : ℤ)
    (P : (Dqc X).FullSubcategory) :
    (Q⟦n⟧ ⟶ sheafHomObj E ((upperTimes f hf).obj P).obj) ≃
      (((push f).obj (tensorObj Q E))⟦n⟧ ⟶ P.obj) :=
  letI : ((tensor Y).flip.obj E).CommShift ℤ :=
    (smallEtaleDerivedTensorProduct B S hS Y).commShift_left E
  ((tensorSheafHomAdj E).homEquiv (Q⟦n⟧) _).symm.trans <|
    (Iso.homCongr ((((tensor Y).flip.obj E).commShiftIso n).app Q) (Iso.refl _)).trans <|
      homEquivUpperTimesShift f hf
        (AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor Y _ _ hQ hE) n P

end HomComputation

/-! ### Claim (2) -/

/-- If `Y` is quasi-compact, `E` pseudo-coherent and `L ∈ D^+_qc(Y)`, then `ℝ𝓗om(E, L) ∈ D^+_qc(Y)`:
it lies in `D_qc(Y)` by Stacks 0A8A, and it is bounded below because `ℝ𝓗om` is étale local
(Stacks 04LX, 08JB) and by Stacks 0A6H on an affine étale chart
(`AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedSheafHom_of_isPseudoCoherent`). -/
theorem dplusQc_sheafHomObj_of_isPseudoCoherent {Y : AlgebraicSpaces B S hS}
    (hY : IsQuasiCompactSpace B S hS Y.1) {E L : D B S hS Y}
    (hE : AlgebraicSpace.IsPseudoCoherent Y E)
    (hL : DplusQc Y L) : DplusQc Y (sheafHomObj E L) := by
  obtain ⟨n, hn⟩ := hL.1
  obtain ⟨c, hc⟩ :=
    AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedSheafHom_of_isPseudoCoherent hY E L hE n
      ((DerivedCategory.isGE_iff L n).2 hn)
  exact ⟨⟨c, (DerivedCategory.isGE_iff _ c).1 hc⟩, sheafHomObj_mem_Dqc_of_isPseudoCoherent hE hL⟩

/-- **Lemma 5.3**, second claim (`lem:quasi-perfect_bounded`), for `f^× P` with `P ∈ D^b_qc(X)`: let
`f : Y ⟶ X` be a morphism of qcqs algebraic spaces (`IsQcqsHom f`, `X` quasi-compact), `E`
`f`-quasi-perfect and pseudo-coherent, and `P ∈ D_qc(X)` bounded.  Then
`ℝ𝓗om(E, f^× P) ∈ D^b_qc(Y)`.  As stated in GL26; `dbqc_sheafHomObj_upperTimes_structureQcObj` is
the case `P = 𝒪_X`.  It is bounded below by Stacks 0E56 (`upperTimes_isGE`)
and 0A6H (`dplusQc_sheafHomObj_of_isPseudoCoherent`), and bounded above by Stacks 0GFH.

Source statement: "Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces. [...] Moreover, if $E$ is $f$-quasi-perfect and pseudocoherent, then
$\mathbb{R}\mathcal{H}om(E, f^\times P) \in D^b_{qc}(Y)$ for all $P \in D^b_{qc}(X)$." -/
@[paper GL26 "lem:quasi-perfect_bounded" "(second claim)"]
theorem dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y}
    (hE : IsQuasiPerfect f E) (hpc : AlgebraicSpace.IsPseudoCoherent Y E)
    (P : (Dqc X).FullSubcategory)
    {a b : ℤ} (haP : P.obj.IsGE a) (hbP : P.obj.IsLE b) :
    Dbqc Y (sheafHomObj E ((upperTimes f hf).obj P).obj) := by
  -- `f^× P ∈ D^+_qc(Y)` (Stacks 0E56), so `ℝ𝓗om(E, f^× P) ∈ D^+_qc(Y)`
  obtain ⟨N, hN⟩ := upperTimes_isGE f hf hXqc
  have hplus : DplusQc Y (sheafHomObj E ((upperTimes f hf).obj P).obj) :=
    dplusQc_sheafHomObj_of_isPseudoCoherent hf.srcQc hpc
      ⟨⟨a - N, (DerivedCategory.isGE_iff _ (a - N)).1 (hN P a haP)⟩,
        ((upperTimes f hf).obj P).property⟩
  -- a compact generator `G` of `D_qc(Y)`; `Rf_*(G ⊗ E)` is perfect
  obtain ⟨G, hG, hgen⟩ := AlgebraicGeometry.Space.exists_isPerfect_generator Y hf.srcQc hf.srcQs
  obtain ⟨G', hG', hgen'⟩ := AlgebraicGeometry.Space.exists_isPerfect_generator X hXqc hf.tgtQs
  have hK : Perf X ((push f).obj (tensorObj G E)) :=
    RingedSite.IsPerfect.of_iso _ (hE.perf_push_tensorObj hG)
      ((push f).mapIso (((tensorBraiding Y).app E).app G))
  -- `Hom(Rf_*(G ⊗ E)[-i], P) = 0` for `i ≫ 0`, as `P` is bounded above (Stacks 0GFH)
  have hXG := (AlgebraicGeometry.Space.tfae_isLE_of_isPerfect_generator X hXqc hf.tgtQs G' hG'
    (fun F hF ↦ (hgen' F).2 hF) P).out 1 7
  obtain ⟨N', hN'⟩ := (hXG.1 ⟨b, hbP⟩ _ hK).1
  -- hence `Hom(G[-i], ℝ𝓗om(E, f^× P)) = 0` for `i ≫ 0`, and Stacks 0GFH applies again
  have hYG := (AlgebraicGeometry.Space.tfae_isLE_of_isPerfect_generator Y hf.srcQc hf.srcQs G hG
    (fun F hF ↦ (hgen F).2 hF) ⟨_, hplus.2⟩).out 1 2
  obtain ⟨c, hc⟩ := hYG.2 ⟨N', fun i hi ↦
    (homEquivShift f hf hE.dqc
      (AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB Y G hG)
      (-i) P).subsingleton_congr.2 (hN' i hi)⟩
  exact ⟨⟨hplus.1, ⟨c, (DerivedCategory.isLE_iff _ c).1 hc⟩⟩, hplus.2⟩

/-- **Lemma 5.3**, second claim (`lem:quasi-perfect_bounded`), the case `P = 𝒪_X`: let `f : Y ⟶ X`
be a morphism of quasi-compact quasi-separated algebraic spaces (`IsQcqsHom f`, `X`
quasi-compact).  If `E` is `f`-quasi-perfect and pseudo-coherent, then
`ℝ𝓗om(E, f^× 𝒪_X) ∈ D^b_qc(Y)`.  GL26's statement (any `P ∈ D^b_qc(X)`) is
`dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE`. -/
theorem dbqc_sheafHomObj_upperTimes_structureQcObj {Y X :
    AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y}
    (hE : IsQuasiPerfect f E) (hpc : AlgebraicSpace.IsPseudoCoherent Y E) :
    Dbqc Y (sheafHomObj E ((upperTimes f hf).obj (structureQcObj X)).obj) :=
  dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE f hf hXqc hE hpc (structureQcObj X)
    (a := 0) (b := 0) (DerivedCategory.instIsGEObjSingleFunctor _ _)
    (DerivedCategory.instIsLEObjSingleFunctor _ _)

/-! ### Claim (3) -/

/-- **Lemma 5.3** (`lem:quasi-perfect_bounded`), third claim: let `f : Y ⟶ X` be a morphism of
quasi-compact quasi-separated algebraic spaces (`IsQcqsHom f`, `X` quasi-compact) and `E` an
`f`-quasi-perfect pseudo-coherent object.  If `f^× 𝒪_X` has coherent cohomology and `Y` is
Noetherian, then `ℝ𝓗om(E, f^× 𝒪_X)` is pseudo-coherent.

The proof uses Stacks 0E56, 0D0S, 08IK. -/
theorem isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y} (hE : IsQuasiPerfect f E)
    (hpc : AlgebraicSpace.IsPseudoCoherent Y E) (hY : AlgebraicSpace.IsNoetherianSpace Y)
    (hω : DerivedCategoryB.derivedCategoryB (coh Y)
      ((upperTimes f hf).obj
        (structureQcObj X)).obj) :
    AlgebraicSpace.IsPseudoCoherent Y (sheafHomObj E ((upperTimes f hf).obj
      (structureQcObj X)).obj) := by
  obtain ⟨N, hN⟩ := upperTimes_isGE
    f hf hXqc
  have hge := hN (structureQcObj X) 0
    (DerivedCategory.instIsGEObjSingleFunctor _ _)
  obtain ⟨⟨-, hba⟩, -⟩ := dbqc_sheafHomObj_upperTimes_structureQcObj f hf hXqc hE
      hpc
  exact isPseudoCoherent_smallEtaleDerivedSheafHom Y hY E _ hpc (0 - N) hge
    (fun i ↦ (coh_iff.1 (hω i)).2) hba

/-- **Lemma 5.3** (`lem:quasi-perfect_bounded`), third claim with its parenthetical: under the
hypotheses of `isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj`,
`ℝ𝓗om(E, f^× 𝒪_X) ∈ D^b_coh(Y)` (claims (2) and (3)).

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces. [...] Lastly, if $f^\times \mathcal{O}_X$ has coherent cohomology and $Y$ is Noetherian,
then $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E, f^\times \mathcal{O}_X)$ is
pseudocoherent (and hence, is in $D^b_{\operatorname{coh}}(Y)$).

Here `f` is a morphism of quasi-compact quasi-separated algebraic spaces and `E` is
`f`-quasi-perfect and pseudo-coherent. -/
@[paper GL26 "lem:quasi-perfect_bounded" "(last claim)"]
theorem dbCoh_sheafHomObj_upperTimes_structureQcObj
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y} (hE : IsQuasiPerfect f E)
    (hpc : AlgebraicSpace.IsPseudoCoherent Y E) (hY : AlgebraicSpace.IsNoetherianSpace Y)
    (hω : DerivedCategoryB.derivedCategoryB (coh Y)
      ((upperTimes f hf).obj
        (structureQcObj X)).obj) :
    DbCoh Y (sheafHomObj E ((upperTimes f hf).obj
      (structureQcObj X)).obj) :=
  dbCoh_iff.2 ⟨dbqc_sheafHomObj_upperTimes_structureQcObj f hf hXqc hE hpc,
    isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj f hf hXqc hE hpc hY hω⟩

end DCAG.RelativelyQuasiPerfect
