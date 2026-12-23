/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.Adjoints.RightAdjointBoundedCoherent
import FourierMukai.Duality.RepresentedCoherentNonVacuity
import FourierMukai.Examples.EllipticFibration.EndUnit
import FourierMukai.Examples.EllipticFibration.SphericalFibre
import FourierMukai.Reflexivity.Involution
import FourierMukai.RelativelyQuasiPerfect.Discharge
import FourierMukai.RelativelyQuasiPerfect.UpperShriekPullbackDischarge

/-!
# GL26 Lemma 8.5 with the internal Hom of `D_qc`

GL26 **Lemma 8.5** (`lem:involution_for_f_perfect`) as stated: for `f` proper between Noetherian
algebraic spaces and the internal Hom `𝐑𝓗om` of `D_qc(Y)`, the canonical morphism
`E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^!𝒪_X), f^!𝒪_X)` is an isomorphism.  It is deduced from the form with the
derived sheaf Hom, `Spaces.Reflexive.isIso_reflexMap_and_isDerivedReflexive_upperShriek`.

## Main results

* `isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect`: **Lemma 8.5**, as stated, for `f`
  proper between Noetherian algebraic spaces and the internal Hom `𝐑𝓗om` of `D_qc(Y)`.
* `nonVacuity_isIso_reflexMap_and_isDerivedReflexive_upperShriek`: the hypotheses of Lemma 8.5
  hold for `f = 𝟙_{h_S}` over an affine Noetherian base and `E = 0`.

## References

* GL26, Lemma 8.5 (`lem:involution_for_f_perfect`); Lemmas 2.22, 5.3, 5.7, 5.15, Proposition
  5.16, Proposition 9.3.

## Tags

reflexive complex, dualizing complex, upper shriek, relatively perfect, algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Reflexive

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Duality
  RelativeFM.Spaces.Reflexive RelativeFM.SpacesVerified.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 8.5** (`lem:involution_for_f_perfect`), as stated: let `f : Y ⟶ X`
be a proper morphism of Noetherian algebraic spaces, `f^!` defined by a Nagata compactification
`c`, and `E` an `f`-perfect pseudo-coherent complex on `Y`.  Then the canonical morphism
`E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^!𝒪_X), f^!𝒪_X)` is an isomorphism, for `𝐑𝓗om` the internal Hom of
`D_qc(Y)` given by a coherator `adj` (Lemma 2.11), and `E` is derived `f^!𝒪_X`-reflexive.

As in GL26: `f` is a 1-morphism of `(Sp/S)_{Noeth,sep,fp}` (`isNoethSepFpHom_of_isProperHom`),
`Spaces.Reflexive.isIso_reflexMap_and_isDerivedReflexive_upperShriek` gives the isomorphism for the
derived sheaf Hom `ℝ𝓗om` and the
reflexivity, and Lemma 2.11 with Stacks 0A8A passes to `𝐑𝓗om`: `f^!𝒪_X ∈ D^+_coh(Y)` (Lemma
5.15), so `ℝ𝓗om(E, f^!𝒪_X)` and `ℝ𝓗om(𝐑𝓗om(E, f^!𝒪_X), f^!𝒪_X)` have quasi-coherent cohomology,
and the two canonical morphisms correspond (`isIso_qcReflexMap_iff`).  **Remark 5.17**: this is
the variation of Proposition 5.16 (`prop:ballard_quasi_perfect_involution`) for `f^!`.

Source statement: "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces. If
$E$ is an $f$-perfect pseudocoherent complex on $Y$, then there exists a canonical isomorphism
$$E \to \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E, f^! \mathcal{O}_{X}) , f^! \mathcal{O}_{X}).$$
In fact, $E$ is derived $f^! \mathcal{O}_{X}$-reflexive."

Source statement (Remark 5.17): A variation of \Cref{prop:ballard_quasi_perfect_involution} for
$f^!$ is proved in \Cref{lem:involution_for_f_perfect}. -/
@[paper GL26 "lem:involution_for_f_perfect",
  paper GL26 "5.17" "(Lemma 8.5: the variation of Proposition 5.16 for f^!)"]
theorem isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect
    {hZ : B.Contains (⊤_ Scheme.{u})} {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hY : IsNoetherianSpace hZ Y) (hX : IsNoetherianSpace hZ X) (hfp : IsProperHom f)
    (c : Compactification f) {Q : D B S hS Y ⥤ (Spaces.Dqc Y).FullSubcategory}
    (adj : (Spaces.Dqc Y).ι ⊣ Q) {E : D B S hS Y} (hrp : IsRelativelyPerfect f E)
    (hpc : IsPseudoCoherent Y E) :
    IsIso (qcReflexMap adj ⟨E, hrp.1⟩
        ((upperShriek
          c hX.1 hX.2.1).obj (QuasiPerfectRest.structureQcObj X))) ∧
      IsDerivedReflexive E ((upperShriek
        c hX.1 hX.2.1).obj
          (QuasiPerfectRest.structureQcObj X)).obj := by
  have hf := BaseChangeAdjoints.isNoethSepFpHom_of_isProperHom hZ hY hX hfp
  obtain ⟨hδ, hrefl⟩ := Spaces.Reflexive.isIso_reflexMap_and_isDerivedReflexive_upperShriek hZ hf
      hfp c hrp hpc
  refine ⟨?_, hrefl⟩
  set A := (upperShriek
    c hX.1 hX.2.1).obj (QuasiPerfectRest.structureQcObj X)
  have hA : Coherence.DplusCoh Y A.obj := Duality.dplusCoh_upperShriek_obj hZ hf
      c _
    (structureQcObj_mem_dplusCoh
      hZ hX)
  have hAqc : DplusQc Y A.obj := ⟨hA.1, fun n => (hA.2 n).1⟩
  have hD : Spaces.Dqc Y (sheafHomObj E A.obj) :=
    sheafHomObj_mem_Dqc_of_isPseudoCoherent hpc hAqc
  have := isIso_counit_app_of_mem adj hD
  have hDD : Spaces.Dqc Y (sheafHomObj ((Spaces.Dqc Y).ι.obj ((qcHom adj ⟨E, hrp.1⟩).obj A))
      A.obj) :=
    sheafHomObj_mem_Dqc_of_isPseudoCoherent
      (Spaces.isPseudoCoherent_of_iso (asIso (adj.counit.app (sheafHomObj E A.obj))).symm
        hrefl.boundedPseudoCoherent_sheafHom.2) hAqc
  exact (isIso_qcReflexMap_iff adj ⟨E, hrp.1⟩ A hD hDD).2 hδ

open ZeroObject in
/-- **Non-vacuity of Lemma 8.5**: over an affine Noetherian base `S`, `f = 𝟙_{h_S}`
is a proper 1-morphism of `(Sp/S)_{Noeth,sep,fp}` with a Nagata compactification `c`, `E = 0` is
`f`-perfect and pseudo-coherent, and the conclusion of
`Spaces.Reflexive.isIso_reflexMap_and_isDerivedReflexive_upperShriek` holds. -/
theorem nonVacuity_isIso_reflexMap_and_isDerivedReflexive_upperShriek
    (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] [IsNoetherian S] :
    ∃ (hf : IsNoethSepFpHom hZ (𝟙 (baseSpace B S hS))) (_ : IsProperHom (𝟙 (baseSpace B S hS)))
      (c : Compactification (𝟙 (baseSpace B S hS))),
      IsRelativelyPerfect (𝟙 (baseSpace B S hS)) (0 : D B S hS (baseSpace B S hS)) ∧
      IsPseudoCoherent (baseSpace B S hS) (0 : D B S hS (baseSpace B S hS)) ∧
      IsIso (reflexMap (0 : D B S hS (baseSpace B S hS))
        ((upperShriek
          c hf.noetherian_target.1 hf.noetherian_target.2.1).obj
            (QuasiPerfectRest.structureQcObj (baseSpace B S hS))).obj) := by
  obtain ⟨hf, hfp, ⟨c⟩⟩ := nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS
    (isQuasiCompactOfIsIso B S hS)
    (affineQuasiSeparated B S hS) hZ
  have hrp := isRelativelyPerfect_of_isZero (𝟙 (baseSpace B S hS))
    (isZero_zero (D B S hS (baseSpace B S hS)))
  have hpc := IsPseudoCoherent_of_isZero (isZero_zero (D B S hS (baseSpace B S hS)))
  exact ⟨hf, hfp, c, hrp, hpc,
    (Spaces.Reflexive.isIso_reflexMap_and_isDerivedReflexive_upperShriek hZ hf hfp c hrp hpc).1⟩

end RelativeFM.SpacesVerified.Reflexive

open RelativeFM.SpacesVerified.Reflexive in
#print axioms isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect
open RelativeFM.SpacesVerified.Reflexive in
#print axioms nonVacuity_isIso_reflexMap_and_isDerivedReflexive_upperShriek
