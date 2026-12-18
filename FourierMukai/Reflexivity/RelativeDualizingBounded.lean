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

/-!
# The relative dualizing complex of a proper flat morphism is bounded

For a proper flat morphism `f : Y ⟶ X` of Noetherian algebraic spaces, `f^!𝒪_X ∈ D^b_coh(Y)`
(GL26 Example 8.4).

## Main definitions

* `sheafHomStructureObjIso X`: `R𝓗om(𝒪_X, -) ≅ 𝟭` on `D(𝒪_X)`.

## Main results

* `isRelativelyPerfect_structureObj_of_isFlatHom`: for `f` flat, `𝒪_Y` is `f`-perfect.
* `dbCoh_upperShriek_structureQcObj_of_isFlatHom`: **Example 8.4**, `f^!𝒪_X ∈ D^b_coh(Y)`.

## Implementation notes

The proof follows GL26's first steps and then takes a shorter route to `D^-`: `𝒪_Y` is
`f`-perfect, hence `f`-quasi-perfect (Proposition 6.2); `f^×𝒪_X ≅ f^!𝒪_X` (Lemma 2.22) lies in
`D^+_coh(Y)` (Lemma 5.15); and Lemma 5.3 (claims (2) and (3)) puts
`R𝓗om(𝒪_Y, f^×𝒪_X) ≅ f^×𝒪_X` in `D^b_coh(Y)`.  GL26 instead bounds `f^!𝒪_X` above by a compact
generator and Stacks 0GFH; Lemma 5.3 rests on the same boundedness.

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

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`R𝓗om(𝒪_X, -) ≅ 𝟭`** on `D(𝒪_X)`: the right adjoint of `- ⊗^L 𝒪_X ≅ 𝟭` (the right unitor
of the monoidal structure `Mates.monoidalD X`, Stacks 08J8 for the adjunction). -/
def sheafHomStructureObjIso (X : AlgebraicSpaces B S hS) :
    (sheafHom X).obj (op (Kernels.structureObj X)) ≅ 𝟭 (D B S hS X) :=
  letI := Mates.monoidalD X
  ((tensorSheafHomAdj (Kernels.structureObj X)).ofNatIsoLeft
    (NatIso.ofComponents (F := (tensor X).flip.obj (Kernels.structureObj X)) (G := 𝟭 _)
      (fun K => ρ_ K) (fun f => rightUnitor_naturality f))).rightAdjointUniq Adjunction.id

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

Proof: `𝒪_Y` is `f`-perfect (`isRelativelyPerfect_structureObj_of_isFlatHom`), hence
`f`-quasi-perfect (Proposition 6.2); `f^×𝒪_X ≅ f^!𝒪_X` (Lemma 2.22) lies in `D^+_coh(Y)`
(Lemma 5.15); Lemma 5.3 puts `R𝓗om(𝒪_Y, f^×𝒪_X) ≅ f^×𝒪_X` (`sheafHomStructureObjIso`) in
`D^b_coh(Y)`.  The paper's route to `D^-` (a compact generator and Stacks 0GFH) is replaced by
Lemma 5.3, which rests on the same boundedness. -/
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
  have hb := SpacesVerified.dbCoh_sheafHomObj_upperTimes_structureSheafQc f hp hX.1 hqp hpc hY hω.2
  exact (DbCoh Y).prop_of_iso (((sheafHomStructureObjIso Y).app _) ≪≫ (Dqc Y).ι.mapIso (e.app O))
    hb

end RelativeFM.Spaces.Reflexive
