/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.RightAdjointBoundedCoherent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.EndUnit
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.SphericalFibre
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.Involution
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Bounded
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.TensorComparisonIso

/-!
# GL26 Lemma 8.5 with the internal Hom of `D_qc`

GL26 **Lemma 8.5** (`lem:involution_for_f_perfect`) as stated: for `f` proper between Noetherian
algebraic spaces and the internal Hom `𝐑𝓗om` of `D_qc(Y)`, the canonical morphism
`E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^!𝒪_X), f^!𝒪_X)` is an isomorphism.  It is deduced from the form with the
derived sheaf Hom, `Reflexivity.isIso_reflexMap_and_isDerivedReflexive_upperShriek`.

## Main results

* `isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect`: **Lemma 8.5**, as stated, for `f`
  proper between Noetherian algebraic spaces and the internal Hom `𝐑𝓗om` of `D_qc(Y)`.

## References

* GL26, Lemma 8.5 (`lem:involution_for_f_perfect`); Lemmas 2.22, 5.3, 5.7, 5.15, Proposition
  5.16, Proposition 9.3.

## Tags

reflexive complex, dualizing complex, upper shriek, relatively perfect, algebraic space
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Reflexivity

open DCAG.AlgebraicSpace DCAG.Duality DCAG.RelativelyPerfect
  DCAG.RelativelyQuasiPerfect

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
`Reflexivity.isIso_reflexMap_and_isDerivedReflexive_upperShriek` gives the isomorphism for the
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
    {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hY : IsNoetherianSpace Y) (hX : IsNoetherianSpace X) (hfp : IsProperHom f)
    (c : Duality.Compactification f) {Q : D B S hS Y ⥤ (AlgebraicSpace.Dqc Y).FullSubcategory}
    (adj : (AlgebraicSpace.Dqc Y).ι ⊣ Q) {E : D B S hS Y}
    (hrp : RelativelyPerfect.IsRelativelyPerfect f E)
    (hpc : AlgebraicSpace.IsPseudoCoherent Y E) :
    IsIso (qcReflexMap adj ⟨E, hrp.dqc⟩
        ((upperShriek
          c hX.1 hX.2.1).obj (IntegralTransform.structureQcObj X))) ∧
      IsDerivedReflexive E ((upperShriek
        c hX.1 hX.2.1).obj
          (IntegralTransform.structureQcObj X)).obj := by
  have hf := BaseChange.isNoethSepFpHom_of_isProperHom hY hX hfp
  obtain ⟨hδ, hrefl⟩ := DCAG.Reflexivity.isIso_reflexMap_and_isDerivedReflexive_upperShriek
    hf
      hfp c hrp hpc
  refine ⟨?_, hrefl⟩
  set A := (upperShriek
    c hX.1 hX.2.1).obj (IntegralTransform.structureQcObj X)
  have hA : AlgebraicSpace.DplusCoh Y A.obj := Duality.dplusCoh_upperShriek_obj hf
      c _
    (structureQcObj_mem_dplusCoh
      hX)
  have hAqc : DplusQc Y A.obj := ⟨hA.1, fun n ↦ (coh_iff.1 (hA.2 n)).1⟩
  have hD : AlgebraicSpace.Dqc Y (sheafHomObj E A.obj) :=
    sheafHomObj_mem_Dqc_of_isPseudoCoherent hpc hAqc
  have hDD : AlgebraicSpace.Dqc Y
    (sheafHomObj ((AlgebraicSpace.Dqc Y).ι.obj ((qcHom adj ⟨E, hrp.dqc⟩).obj A))
      A.obj) :=
    sheafHomObj_mem_Dqc_of_isPseudoCoherent
      (AlgebraicSpace.isPseudoCoherent_of_iso (qcHomObjIso adj ⟨E, hrp.dqc⟩ A hD).symm
        hrefl.boundedPseudoCoherent_sheafHom.isPseudoCoherent) hAqc
  exact (isIso_qcReflexMap_iff adj ⟨E, hrp.dqc⟩ A hD hDD).2 hδ

end DCAG.Reflexivity
