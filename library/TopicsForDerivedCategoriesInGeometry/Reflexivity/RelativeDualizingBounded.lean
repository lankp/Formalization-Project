/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BoundedAboveCriterion
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.HomVanishing
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.RightAdjointBoundedCoherent
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.BaseChangePseudoCoherent
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.PreservationCriterion
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.CoherentTestObjects
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.PerfectViaCoherent
public import TopicsForDerivedCategoriesInGeometry.Duality.ShriekCoherent
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.StructureSheaf
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Bounded
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.TensorComparisonIso

/-!
# The relative dualizing complex of a proper flat morphism is bounded

For a proper flat morphism `f : Y ⟶ X` of Noetherian algebraic spaces, `f^!𝒪_X ∈ D^b_coh(Y)`
(GL26 Example 8.4).

## Main results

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

public noncomputable section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Reflexivity

open DCAG.AlgebraicSpace DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`f^×F` is bounded above** when `Rf_*` preserves perfect complexes and `F ∈ D_qc(X)` is bounded
above: for a perfect generator `G` of `D_qc(Y)`, `Hom(G[-i], f^×F) ≅ Hom((Rf_*G)[-i], F)` vanishes
for `i ≫ 0`.  Both steps are Stacks 0GFH. -/
theorem exists_isLE_upperTimes_obj {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : Duality.IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hpush : IsQuasiPerfectHom f) (F : (Dqc X).FullSubcategory) {b : ℤ} (hF : F.obj.IsLE b) :
    ∃ a : ℤ, ((Duality.upperTimes f hf).obj F).obj.IsLE a := by
  obtain ⟨G, hGcg⟩ := RelativelyQuasiPerfect.exists_isCompactGeneratorQc Y hf.srcQc hf.srcQs
  have hG : Perf Y G.obj :=
    (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Y hf.srcQc hf.srcQs G).1
      hGcg.isCompactObject
  have hGg' (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2)
      (hE : ∀ n : ℤ, Subsingleton (G.obj⟦n⟧ ⟶ E.obj)) : Limits.IsZero E.obj :=
    hGcg.isZero E.obj E.property fun n g ↦ (hE n).elim g 0
  obtain ⟨P, hPcg⟩ := RelativelyQuasiPerfect.exists_isCompactGeneratorQc X hXqc hf.tgtQs
  have hP : Perf X P.obj :=
    (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hXqc hf.tgtQs P).1
      hPcg.isCompactObject
  have hX := (AlgebraicGeometry.Space.tfae_isLE_of_isPerfect_generator X hXqc hf.tgtQs P.obj hP
    (fun E hE ↦ hPcg.isZero E.obj E.property fun n g ↦ (hE n).elim g 0) F).out 1 7
  have hY := (AlgebraicGeometry.Space.tfae_isLE_of_isPerfect_generator Y hf.srcQc hf.srcQs G.obj hG
    hGg' ((Duality.upperTimes f hf).obj F)).out 1 2
  obtain ⟨⟨N, hN⟩, -⟩ := hX.1 ⟨b, hF⟩ ((push f).obj G.obj) (hpush.perf_push hG)
  exact hY.2 ⟨N, fun i hi ↦
    (RelativelyQuasiPerfect.homEquivUpperTimesShift f hf G.property (-i)
      F).subsingleton_congr.2 (hN i hi)⟩

/-- **Example 8.4** (`ex:relative_dualizing_is_bounded`): for `f : Y ⟶ X` a proper flat morphism
of Noetherian algebraic spaces, `f^!𝒪_X ∈ D^b_coh(Y)`, for `f^! = Lj^* ∘ p^×` defined by any
Nagata compactification `c : f = p ∘ j`.

Source statement: Let $f\colon Y \to X$ be a proper flat morphism of Noetherian algebraic
spaces. Then $f^! \mathcal{O}_X \in D^b_{\operatorname{coh}}(Y)$.

`𝒪_Y` is `f`-perfect (`RelativelyPerfect.isRelativelyPerfect_structureObj_of_isFlatHom`), so `Rf_*`
preserves perfect complexes (Proposition 6.2); `f^!𝒪_X ∈ D^+_coh(Y)` (Lemma 5.15), and it is bounded
above by Stacks 0GFH (`exists_isLE_upperTimes_obj`). -/
@[paper GL26 "ex:relative_dualizing_is_bounded"]
theorem dbCoh_upperShriek_structureQcObj_of_isFlatHom
    {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hY : IsNoetherianSpace Y)
    (hX : IsNoetherianSpace X) (hfp : IsProperHom f) (hfl : IsFlatHom f)
    (c : Duality.Compactification f) :
    DbCoh Y ((Duality.upperShriek c hX.1 hX.2.1).obj (IntegralTransform.structureQcObj X)).obj := by
  have hpN := BaseChange.isNoethSepFpHom_of_isProperHom hY hX hfp
  have hp := hpN.isQcqsHom
  obtain ⟨e⟩ := Duality.nonempty_upperTimes_iso_upperShriek_of_isProperHom hpN hfp c
  let O := IntegralTransform.structureQcObj X
  have hω : AlgebraicSpace.DplusCoh Y ((Duality.upperTimes f hp).obj O).obj :=
    dplusCoh_of_iso ((Dqc _).ι.mapIso (e.app O)).symm
      (DCAG.Duality.dplusCoh_upperShriek_obj hpN c O
        (structureQcObj_mem_dplusCoh hX))
  have hpc : AlgebraicSpace.IsPseudoCoherent Y (IntegralTransform.structureObj Y) :=
    RingedSite.isPseudoCoherent_of_isPerfect_general _ (RelativelyQuasiPerfect.perf_structureObj Y)
  have hqp : IsQuasiPerfect f (IntegralTransform.structureObj Y) :=
    (BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh f hX
      hY hfp _ (BaseChange.dminusCoh_of_isPseudoCoherent
        hY (IntegralTransform.Dqc_structureObj Y) hpc)).1.1
      (RelativelyPerfect.isRelativelyPerfect_structureObj_of_isFlatHom f hfl)
  -- `Rf_*P ≅ Rf_*(𝒪_Y ⊗^L P)`
  have hpush : IsQuasiPerfectHom f := RelativelyPerfect.isQuasiPerfectHom_iff.2 fun P hP ↦
    letI := Mates.monoidalD Y
    RingedSite.IsPerfect.of_iso _ (hqp.perf_push_tensorObj hP) ((push f).mapIso (λ_ P))
  obtain ⟨a, ha⟩ := exists_isLE_upperTimes_obj f hp hX.1 hpush O (b := 0)
    (DerivedCategory.instIsLEObjSingleFunctor _ _)
  have ha' (i : ℤ) (hi : a < i) := DerivedCategory.isZero_of_isLE _ a i hi (hX := ha)
  have hb : DbCoh Y ((Duality.upperTimes f hp).obj O).obj :=
    dbCoh_iff.2 ⟨⟨⟨hω.1, a, ha'⟩, ((Duality.upperTimes f hp).obj O).property⟩,
      (AlgebraicGeometry.Space.isPseudoCoherent_iff_isCoherent_homology B.contains_terminal Y hY
        _).2 ⟨⟨a, ha'⟩,
        fun i ↦ { toIsQuasicoherentOnSite := (coh_iff.1 (hω.2 i)).1
                  toIsCoherentOnSite := (coh_iff.1 (hω.2 i)).2 }⟩⟩
  exact (DbCoh Y).prop_of_iso ((Dqc Y).ι.mapIso (e.app O)) hb

end DCAG.Reflexivity
