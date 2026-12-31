/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import TopicsForDerivedCategoriesInGeometry.Duality.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.AlgebraicSpace.InternalHom
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Bounded
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.UpperTimesIdentity

/-!
# Non-vacuity of the hypotheses of
`library/TopicsForDerivedCategoriesInGeometry/RelativelyQuasiPerfect/`

The hypothesis-carrying notions of GL26 Lemmas 5.3 and 5.9 as rendered in
`library/TopicsForDerivedCategoriesInGeometry/RelativelyQuasiPerfect/` are satisfiable.  On the
affine (quasi-compact,
quasi-separated) space `X = h_{T₀}` of an affine object `T₀` of the site:

* the identity `𝟙 X` satisfies the hypotheses of Stacks 0E55 (`IsQcqsHom`, `isQcqsHom_id`);
* `X` has a coherator (`coheratorAdj`, Stacks 0CR4);
* `E = 0` is `𝟙`-quasi-perfect (`isQuasiPerfect_of_isZero`), pseudo-coherent and in `D_qc`;
* `𝒪_X[0]` is bounded (degree `0`).

So **Lemma 5.9** (`pushQcQcHomUpperTimesIso`) and **Lemma 5.3** (`isQuasiPerfect_tensorObj_of_perf`,
`dbqc_sheafHomObj_upperTimes_structureQcObj`) apply (`pushQcQcHomUpperTimesIso_nonVacuity`,
`isQuasiPerfect_tensorObj_and_dbqc_sheafHomObj_nonVacuity`).  They use AxiomMath's
`AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine` (affine schemes are
quasi-separated), `isQuasiCompact_of_isIso` (isomorphisms are quasi-compact) and
`AlgebraicGeometry.Space.isLeftAdjoint_ι_qcohDerived`.

## Main results

* `DCAG.Examples.isQcqsHom_id`: the identity of a quasi-compact quasi-separated algebraic
  space satisfies the hypotheses of Stacks 0E55.
* `DCAG.Examples.pushQcQcHomUpperTimesIso_nonVacuity`: non-vacuity of Lemma 5.9
  (`lem:neeman23lem5_3`): on the affine space `X = h_{T₀}`, with `f = 𝟙`, the coherator of `X` and
  `E = 0`, every hypothesis of `pushQcQcHomUpperTimesIso` holds.
* `DCAG.Examples.isQuasiPerfect_tensorObj_and_dbqc_sheafHomObj_nonVacuity`: non-vacuity of
  Lemma 5.3 (`lem:quasi-perfect_bounded`): first two claims: on the affine space `X = h_{T₀}`,
  with `f = 𝟙` and `E = Q = 0`, `E` is `𝟙`-quasi-perfect and pseudo-coherent, `Q` is perfect, and
  the conclusions of `isQuasiPerfect_tensorObj_of_perf` and
  `dbqc_sheafHomObj_upperTimes_structureQcObj` hold.
* `DCAG.Examples.isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj_nonVacuity`:
  non-vacuity of Lemma 5.3, claim (3) (`lem:quasi-perfect_bounded`): on every Noetherian algebraic
  space `X`, `f = 𝟙 X` and `E = 0` satisfy every hypothesis of
  `isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj`: `f` is a morphism of quasi-compact
  quasi-separated spaces (`isQcqsHom_id`), `E` is `f`-quasi-perfect and pseudo-coherent, and `f^×
  𝒪_X` has coherent cohomology.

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

/-- The identity of a quasi-compact quasi-separated algebraic space satisfies the hypotheses of
Stacks 0E55. -/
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

/-- **Non-vacuity of Lemma 5.3, claim (3)** (`lem:quasi-perfect_bounded`): on every Noetherian
algebraic space `X`, `f = 𝟙 X` and `E = 0` satisfy every hypothesis of
`isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj`: `f` is a morphism of quasi-compact
quasi-separated
spaces (`isQcqsHom_id`), `E` is `f`-quasi-perfect and pseudo-coherent, and
`f^× 𝒪_X` has coherent cohomology.  A Noetherian algebraic space exists: the base space of an
affine Noetherian `S` (`nonVacuity_isPseudoCoherent_iff_isPseudoCoherent_pull`). -/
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
