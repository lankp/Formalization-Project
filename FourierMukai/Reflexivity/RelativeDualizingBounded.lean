/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.Adjoints.RightAdjointBoundedCoherent
import FourierMukai.BaseChange.Properness.CoherentTestObjects
import FourierMukai.RelativelyQuasiPerfect.UpperShriekPullbackDischarge
import FourierMukai.BaseChange.Properness.PerfectViaCoherent
import FourierMukai.BaseChange.BoundedCoherent.BaseChangePseudoCoherent
import FourierMukai.BaseChange.BoundedCoherent.PreservationCriterion
import FourierMukai.Duality.ShriekCoherent
import FourierMukai.Mates.Monoidal
import FourierMukai.RelativelyQuasiPerfect.Discharge
import FourierMukai.WeakApproximability.AlgebraicSpace.HomVanishing
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.BoundedAboveCriterion

/-!
# The relative dualizing complex of a proper flat morphism is bounded

For a proper flat morphism `f : Y ⟶ X` of Noetherian algebraic spaces, `f^!𝒪_X ∈ D^b_coh(Y)`
(GL26 Example 8.4).

## Main definitions

* `homEquivUpperTimesShift`: `Hom(P[n], f^×F) ≃ Hom((Rf_*P)[n], F)`.

## Main results

* `isRelativelyPerfect_structureObj_of_isFlatHom`: for `f` flat, `𝒪_Y` is `f`-perfect.
* `exists_isLE_upperTimes_obj`: `f^×F` is bounded above when `Rf_*` preserves perfect complexes and
  `F` is bounded above.
* `dbCoh_upperShriek_structureQcObj_of_isFlatHom`: **Example 8.4**, `f^!𝒪_X ∈ D^b_coh(Y)`.

## Implementation notes

`𝒪_Y` is `f`-perfect, hence `Rf_*Perf(Y) ⊆ Perf(X)` (Proposition 6.2), and `f^!𝒪_X ∈ D^+_coh(Y)`
(Lemma 5.15).  For a compact generator `G ∈ Perf(Y)`, `Hom(G[n], f^!𝒪_X) ≅ Hom(Rf_*G[n], 𝒪_X)`
vanishes for `n ≪ 0`, and so `f^!𝒪_X ∈ D^-_coh(Y)`, both by Stacks 0GFH (AxiomMath's
`AlgebraicGeometry.Space.tfae_isLE_of_isPerfect_generator`).

## References

* [GL26, Example 8.4] (`ex:relative_dualizing_is_bounded`).
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Reflexive

open RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `Hom(P[n], f^×F) ≃ Hom((Rf_*P)[n], F)` for `P ∈ D_qc(Y)` and `F ∈ D_qc(X)`: the adjunction
`Rf_* ⊣ f^×` on `D_qc`, and the compatibility of `Rf_*` with shifts. -/
def homEquivUpperTimesShift {hZ : B.Contains (⊤_ Scheme.{u})} {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : Duality.IsQcqsHom hZ f) {P : D B S hS Y} (hP : Dqc Y P) (n : ℤ)
    (F : (Dqc X).FullSubcategory) :
    (P⟦n⟧ ⟶ ((Duality.upperTimes f hf).obj F).obj) ≃ (((push f).obj P)⟦n⟧ ⟶ F.obj) :=
  let T : (Dqc Y).FullSubcategory := ⟨P⟦n⟧, LP26.qcohDerived_shift Y hP n⟩
  letI : (push f).CommShift ℤ := (pullPushAdj f).rightAdjointCommShift ℤ
  ((Dqc Y).fullyFaithfulι.homEquiv (X := T)).symm.trans <|
    ((Duality.upperTimesAdj f hf).homEquiv T F).symm.trans <|
      (Dqc X).fullyFaithfulι.homEquiv.trans <|
        Iso.homCongr (((push f).commShiftIso n).app P) (Iso.refl F.obj)

/-- **`f^×F` is bounded above** when `Rf_*` preserves perfect complexes and `F ∈ D_qc(X)` is bounded
above: for a perfect generator `G` of `D_qc(Y)`, `Hom(G[-i], f^×F) ≅ Hom((Rf_*G)[-i], F)` vanishes
for `i ≫ 0`.  Both steps are Stacks 0GFH. -/
theorem exists_isLE_upperTimes_obj (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : Duality.IsQcqsHom hZ f) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hpush : IsQuasiPerfectHom f) (F : (Dqc X).FullSubcategory) {b : ℤ} (hF : F.obj.IsLE b) :
    ∃ a : ℤ, ((Duality.upperTimes f hf).obj F).obj.IsLE a := by
  obtain ⟨G, hGc, hGg⟩ := BoxGeneration.exists_isCompactGeneratorQc Y hf.srcQc hZ hf.srcQs
  have hG : Perf Y G.obj :=
    (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Y hf.srcQc hf.srcQs G).1 hGc
  have hGg' (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2)
      (hE : ∀ n : ℤ, Subsingleton (G.obj⟦n⟧ ⟶ E.obj)) : Limits.IsZero E.obj :=
    hGg E.obj E.property fun n g ↦ (hE n).elim g 0
  obtain ⟨P, hPc, hPg⟩ := BoxGeneration.exists_isCompactGeneratorQc X hXqc hZ hf.tgtQs
  have hP : Perf X P.obj :=
    (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hXqc hf.tgtQs P).1 hPc
  have hX := (AlgebraicGeometry.Space.tfae_isLE_of_isPerfect_generator X hXqc hf.tgtQs P.obj hP
    (fun E hE ↦ hPg E.obj E.property fun n g ↦ (hE n).elim g 0) F).out 1 7
  have hY := (AlgebraicGeometry.Space.tfae_isLE_of_isPerfect_generator Y hf.srcQc hf.srcQs G.obj hG
    hGg' ((Duality.upperTimes f hf).obj F)).out 1 2
  obtain ⟨⟨N, hN⟩, -⟩ := hX.1 ⟨b, hF⟩ ((push f).obj G.obj) (hpush _ hG)
  exact hY.2 ⟨N, fun i hi ↦
    (homEquivUpperTimesShift f hf G.property (-i) F).subsingleton_congr.2 (hN i hi)⟩

/-- **`𝒪_Y` is `f`-perfect for `f` flat** (GL26, Example 8.4): `𝒪_Y ⊗^L Lf^*A ≅ Lf^*A`, and flat
pullback preserves `D^b_qc` (`RelPerfect.dbqc_pull_of_isFlat`, Stacks 08F4). -/
theorem isRelativelyPerfect_structureObj_of_isFlatHom {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) : IsRelativelyPerfect f (Kernels.structureObj Y) := by
  let := Mates.monoidalD Y
  exact ⟨Kernels.Dqc_structureObj Y, fun A hA =>
    Perfectness.dbqc_of_iso (λ_ ((pull f).obj A)).symm (RelPerfect.dbqc_pull_of_isFlat f hf hA)⟩

/-- **Example 8.4** (`ex:relative_dualizing_is_bounded`): for `f : Y ⟶ X` a proper flat morphism
of Noetherian algebraic spaces, `f^!𝒪_X ∈ D^b_coh(Y)`, for `f^! = Lj^* ∘ p^×` defined by any
Nagata compactification `c : f = p ∘ j`.

Source statement: Let $f\colon Y \to X$ be a proper flat morphism of Noetherian algebraic
spaces. Then $f^! \mathcal{O}_X \in D^b_{\operatorname{coh}}(Y)$.

`𝒪_Y` is `f`-perfect (`isRelativelyPerfect_structureObj_of_isFlatHom`), so `Rf_*` preserves perfect
complexes (Proposition 6.2); `f^!𝒪_X ∈ D^+_coh(Y)` (Lemma 5.15), and it is bounded above by Stacks
0GFH (`exists_isLE_upperTimes_obj`). -/
@[paper GL26 "ex:relative_dualizing_is_bounded"]
theorem dbCoh_upperShriek_structureQcObj_of_isFlatHom (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hY : IsNoetherianSpace hZ Y)
    (hX : IsNoetherianSpace hZ X) (hfp : IsProperHom f) (hfl : IsFlatHom f)
    (c : Duality.Compactification f) :
    DbCoh Y ((Duality.upperShriek c hX.1 hX.2.1).obj (QuasiPerfectRest.structureQcObj X)).obj := by
  have hpN := BaseChangeAdjoints.isNoethSepFpHom_of_isProperHom hZ hY hX hfp
  have hp := hpN.isQcqsHom
  obtain ⟨e⟩ := Duality.nonempty_upperTimes_iso_upperShriek_of_isProperHom hpN hfp c
  let O := QuasiPerfectRest.structureQcObj X
  have hω : Coherence.DplusCoh Y ((Duality.upperTimes f hp).obj O).obj :=
    dplusCoh_of_iso ((Dqc _).ι.mapIso (e.app O)).symm
      (SpacesVerified.Duality.dplusCoh_upperShriek_obj hZ hpN c O
        (structureQcObj_mem_dplusCoh hZ hX))
  have hpc : IsPseudoCoherent Y (Kernels.structureObj Y) :=
    RingedSite.isPseudoCoherent_of_isPerfect_general _ (QuasiPerfectRest.perf_structureObj Y)
  have hqp : IsQuasiPerfect f (Kernels.structureObj Y) :=
    (Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh hZ f hX
      hY hfp _ (Properness.dminusCoh_of_isPseudoCoherent hZ
        hY (Kernels.Dqc_structureObj Y) hpc)).1.1
      (isRelativelyPerfect_structureObj_of_isFlatHom f hfl)
  -- `Rf_*P ≅ Rf_*(𝒪_Y ⊗^L P)`
  have hpush : IsQuasiPerfectHom f := fun P hP ↦
    letI := Mates.monoidalD Y
    RingedSite.IsPerfect.of_iso _ (hqp.2 P hP) ((push f).mapIso (λ_ P))
  obtain ⟨a, ha⟩ := exists_isLE_upperTimes_obj hZ f hp hX.1 hpush O (b := 0)
    (DerivedCategory.instIsLEObjSingleFunctor _ _)
  have ha' (i : ℤ) (hi : a < i) := DerivedCategory.isZero_of_isLE _ a i hi (hX := ha)
  have hb : DbCoh Y ((Duality.upperTimes f hp).obj O).obj :=
    ⟨⟨⟨hω.1, a, ha'⟩, ((Duality.upperTimes f hp).obj O).property⟩,
      (AlgebraicGeometry.Space.isPseudoCoherent_iff_isCoherent_homology hZ Y hY _).2 ⟨⟨a, ha'⟩,
        fun i ↦ { toIsQuasicoherentOnSite := (hω.2 i).1, toIsCoherentOnSite := (hω.2 i).2 }⟩⟩
  exact (DbCoh Y).prop_of_iso ((Dqc Y).ι.mapIso (e.app O)) hb

end RelativeFM.Spaces.Reflexive
