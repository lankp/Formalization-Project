/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.RightAdjoint.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.AlgebraicSpace.InternalHom
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonVacuity
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Bounded
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.PushforwardInternalHom
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.UpperTimesIdentity

/-!
# Relatively quasi-perfect complexes for the identity morphism

An object `E` of `D_qc(Y)` is `f`-quasi-perfect, for `f : Y ⟶ X`, if `Rf_*(E ⊗^L P)` is perfect for
every perfect `P` (`IsQuasiPerfect`).  The hypotheses of the first theorems of
`library/TopicsForDerivedCategoriesInGeometry/RelativelyQuasiPerfect/` on this notion are
satisfiable. On the affine (quasi-compact, quasi-separated) space `X = h_{T₀}` of an affine object
`T₀` of the site:

* the identity `𝟙 X` satisfies `IsQcqsHom`, the condition under which `Rf_*` on `D_qc` has a right
  adjoint `f^×` (`isQcqsHom_id`, [Stacks, Tag 0E55]);
* `X` has a coherator, a right adjoint of the inclusion `D_qc(X) ⟶ D(X)` (`coheratorAdj`,
  [Stacks, Tag 0CR4]);
* `E = 0` is `𝟙`-quasi-perfect (`isQuasiPerfect_of_isZero`), pseudo-coherent and in `D_qc`;
* `𝒪_X[0]` is bounded (degree `0`).

So the following theorems apply: `Rf_*R𝓗om(E, f^×P) ≅ R𝓗om(Rf_*E, P)` (`pushQcQcHomUpperTimesIso`,
[GL26, Lemma 5.9]); the tensor product of an `f`-quasi-perfect object with a perfect one is
`f`-quasi-perfect (`isQuasiPerfect_tensorObj_of_perf`), and `R𝓗om(E, f^×𝒪_X)` is bounded with
quasi-coherent cohomology (`dbqc_sheafHomObj_upperTimes_structureQcObj`, [GL26, Lemma 5.3]).

## Main results

* `DCAG.Examples.isQcqsHom_id`: the identity of a quasi-compact quasi-separated algebraic space
  satisfies `IsQcqsHom`.
* `DCAG.Examples.pushQcQcHomUpperTimesIso_nonVacuity`: on the affine space `X = h_{T₀}`, with
  `f = 𝟙`, the coherator of `X` and `E = 0`, every hypothesis of `pushQcQcHomUpperTimesIso` holds.
* `DCAG.Examples.isQuasiPerfect_tensorObj_and_dbqc_sheafHomObj_nonVacuity`: on the affine space
  `X = h_{T₀}`, with `f = 𝟙` and `E = Q = 0`, `E` is `𝟙`-quasi-perfect and pseudo-coherent, `Q` is
  perfect, and the conclusions of `isQuasiPerfect_tensorObj_of_perf` and
  `dbqc_sheafHomObj_upperTimes_structureQcObj` hold.
* `DCAG.Examples.isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj_nonVacuity`:
  on every Noetherian algebraic space `X`, `f = 𝟙 X` and `E = 0` satisfy every hypothesis of
  `isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj`, by which `R𝓗om(E, f^×𝒪_X)` is
  pseudo-coherent.

## References

* [GL26] Lemmas 5.3 and 5.9.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0CR4, 0E55.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space ZeroObject

namespace DCAG.Examples

open DCAG.RelativelyQuasiPerfect

open DCAG.AlgebraicSpace DCAG.RelativelyPerfect

open DCAG.Duality
open DCAG.IntegralTransform (structureQcObj)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The identity of a quasi-compact quasi-separated algebraic space satisfies `IsQcqsHom`, the
condition under which `Rf_*` on `D_qc` has a right adjoint `f^×` ([Stacks, Tag 0E55]). -/
theorem isQcqsHom_id
    {X : AlgebraicSpaces B S hS} (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsQuasiSeparatedSpace X) : IsQcqsHom (𝟙 X) :=
  ⟨hqc, hqs, hqs, isQuasiCompact_of_isIso B S hS (𝟙 X.1),
    isQuasiSeparated_of_isSeparated B S hS (isSeparated_of_isIso B S hS (𝟙 X.1))⟩

/-- **Non-vacuity of Lemma 5.9** (`lem:neeman23lem5_3`): on the affine space `X = h_{T₀}`, with
`f = 𝟙`, the coherator of `X` and `E = 0`, every hypothesis of `pushQcQcHomUpperTimesIso` holds. -/
theorem pushQcQcHomUpperTimesIso_nonVacuity (T₀ : BigFppfOver B S
    hS)
    (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ (hqc : IsQuasiCompactSpace B S hS (Space.representedSpace T₀).1)
      (hqs : IsQuasiSeparatedSpace (Space.representedSpace T₀)),
      Nonempty (upperTimes _ (isQcqsHom_id hqc hqs) ⋙
          qcHom (coheratorAdj _ hqc hqs) (zeroQc _) ⋙
            pushQc _ (isQcqsHom_id hqc hqs).qc (isQcqsHom_id hqc hqs).qs ≅
        qcHom (coheratorAdj _ hqc hqs)
          ((pushQc _ (isQcqsHom_id hqc hqs).qc
            (isQcqsHom_id hqc hqs).qs).obj (zeroQc _))) := by
  obtain ⟨hqc, hqs, -, -⟩ := AlgebraicSpace.nonVacuity_affine_univ T₀ hT₀
  exact ⟨hqc, hqs, ⟨pushQcQcHomUpperTimesIso _ (isQcqsHom_id
      hqc hqs)
    (coheratorAdj _ hqc hqs) (coheratorAdj _ hqc hqs) (zeroQc _)⟩⟩

/-- **Non-vacuity of Lemma 5.3** (`lem:quasi-perfect_bounded`), first two claims: on the affine
space `X = h_{T₀}`, with `f = 𝟙` and `E = Q = 0`, `E` is `𝟙`-quasi-perfect and pseudo-coherent, `Q`
is perfect, and the conclusions of `isQuasiPerfect_tensorObj_of_perf` and
`dbqc_sheafHomObj_upperTimes_structureQcObj` hold. -/
theorem isQuasiPerfect_tensorObj_and_dbqc_sheafHomObj_nonVacuity
    (T₀ : BigFppfOver B S hS)
    (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ (hqc : IsQuasiCompactSpace B S hS (Space.representedSpace T₀).1)
      (hqs : IsQuasiSeparatedSpace (Space.representedSpace T₀)),
      IsQuasiPerfect (𝟙 (Space.representedSpace T₀)) 0 ∧
        AlgebraicSpace.IsPseudoCoherent (Space.representedSpace T₀) 0 ∧
        Perf (Space.representedSpace T₀) 0 ∧
        IsQuasiPerfect (𝟙 (Space.representedSpace T₀)) (tensorObj 0 0) ∧
        Dbqc (Space.representedSpace T₀)
          (sheafHomObj 0 ((upperTimes _ (isQcqsHom_id hqc hqs)).obj
            (structureQcObj _)).obj) := by
  obtain ⟨hqc, hqs, -, -⟩ := AlgebraicSpace.nonVacuity_affine_univ T₀ hT₀
  have hE := isQuasiPerfect_of_isZero (𝟙 (Space.representedSpace T₀)) (isZero_zero _)
  have hpc := isPseudoCoherent_of_isZero (X := Space.representedSpace T₀) (isZero_zero _)
  exact ⟨hqc, hqs, hE, hpc, perf_of_isZero (isZero_zero _),
    isQuasiPerfect_tensorObj_of_perf _ hE (perf_of_isZero (isZero_zero _)),
    dbqc_sheafHomObj_upperTimes_structureQcObj _
      (isQcqsHom_id hqc hqs) hqc hE hpc⟩

/-- **Non-vacuity of Lemma 5.3, claim (3)** (`lem:quasi-perfect_bounded`), by which
`R𝓗om(E, f^×𝒪_X)` is pseudo-coherent: on every Noetherian algebraic space `X`, `f = 𝟙 X` and `E = 0`
satisfy every hypothesis of `isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj`: `f` is a
morphism of quasi-compact quasi-separated spaces (`isQcqsHom_id`), `E` is `f`-quasi-perfect and
pseudo-coherent, and `f^× 𝒪_X` has coherent cohomology.  A Noetherian algebraic space exists: the
base space of an affine Noetherian `S`. -/
theorem isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj_nonVacuity
    (X : AlgebraicSpaces B S hS) (hN : AlgebraicSpace.IsNoetherianSpace X) :
    IsQcqsHom (𝟙 X) ∧ IsQuasiPerfect (𝟙 X) (0 : D B S hS X) ∧
      AlgebraicSpace.IsPseudoCoherent X (0 : D B S hS X) ∧
      ∀ hf : IsQcqsHom (𝟙 X), DerivedCategoryB.derivedCategoryB (coh X)
        ((upperTimes (𝟙 X) hf).obj
          (structureQcObj X)).obj :=
  ⟨isQcqsHom_id hN.1 hN.2.1,
    isQuasiPerfect_of_isZero _ (isZero_zero _), isPseudoCoherent_of_isZero (isZero_zero _),
    fun hf ↦ upperTimes_id_structureSheaf_coh X hf hN⟩

end DCAG.Examples
