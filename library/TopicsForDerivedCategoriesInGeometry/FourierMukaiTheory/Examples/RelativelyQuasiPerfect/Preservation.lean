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
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import TopicsForDerivedCategoriesInGeometry.Duality.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.AlgebraicSpace.InternalHom
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Duality.Compactification
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.RelativelyQuasiPerfect.IdentityMorphism
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.DualRelativelyPerfect
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Preservation
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Shriek
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.SmallCoproducts
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Zero

/-!
# Transforms and relatively quasi-perfect complexes: the zero object on an affine space

The hypotheses of `isQuasiPerfect_snd_iff_perf_transformOver_obj`
(`library/TopicsForDerivedCategoriesInGeometry/RelativelyQuasiPerfect/Preservation.lean`),
`isZero_iff_isZero_push_tensorObj`
(`library/TopicsForDerivedCategoriesInGeometry/RelativelyQuasiPerfect/Zero.lean`) and
`exists_isGE_upperShriek_obj`
(`library/TopicsForDerivedCategoriesInGeometry/RelativelyQuasiPerfect/Shriek.lean`) are satisfiable.

## Main results

* `isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity`: on an affine space `h_{T₀}`, with
  `f = 𝟙`, `E = 0` (which is `𝟙`-quasi-perfect and pseudo-coherent) and `P = 0` (perfect), all
  hypotheses of `isQuasiPerfect_sheafHomObj_upperTimes_of_perf` hold.
* `isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity`: on an affine space
  `h_{T₀}`, with `f = 𝟙`, a coherator of `h_{T₀}` exists (`AlgebraicSpace.coheratorAdj`) and
  `0 ∈ D_qc`; so all hypotheses of `isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom`
  hold.
* `isQuasiPerfect_snd_iff_perf_transformOver_obj_nonVacuity`: on an affine space `h_{T₀}`
  (quasi-compact and quasi-separated) with `S' = Y₁ = Y₂ = h_{T₀}` and `f₁ = f₂ = 𝟙`, the spaces are
  quasi-compact and quasi-separated and `0 ∈ D_qc(Y₁ ×_{S'} Y₂)`.
* `isZero_iff_isZero_push_tensorObj_nonVacuity`: on an affine space `h_{T₀}` (quasi-compact and
  quasi-separated), `𝟙` satisfies `IsQcqsHom` (`isQcqsHom_id`), a compact generator of `D_qc` exists
  (`RelativelyQuasiPerfect.exists_isCompactGeneratorQc`, [Stacks, Tag 09IY]), and `0 ∈ D_qc`.
* `exists_isGE_upperShriek_obj_nonVacuity`: over an affine locally Noetherian base `S`, the identity
  of the base is a separated morphism of finite presentation between Noetherian spaces with a Nagata
  compactification (`nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable`), and
  `0 ∈ D^+_qc`.

## References

* [GL26] Proposition 5.6, Lemmas 5.10, 5.11, 5.13 and 5.14.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 09IY, 0CR4, 0E55.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open ZeroObject

namespace DCAG.Examples

open DCAG.RelativelyQuasiPerfect

open DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace DCAG.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `E` is zero if and only if `Rf_*(E ⊗^L P)` is, for a compact generator `P` of `D_qc(Y)`
([GL26, Lemma 5.13]); the hypotheses can be satisfied: on an affine space `X = h_{T₀}`, with
`f = 𝟙`, a compact generator `P` of `D_qc(X)` exists and `0 ∈ D_qc(X)`, so all hypotheses of
`isZero_iff_isZero_push_tensorObj` hold. -/
theorem isZero_iff_isZero_push_tensorObj_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ (_ : IsQuasiCompactSpace B S hS (Space.representedSpace T₀).1)
      (_ : IsQuasiSeparatedSpace (Space.representedSpace T₀)),
      IsQcqsHom (𝟙 (Space.representedSpace T₀)) ∧
      (∃ P : Space.QuasicoherentDerivedCategory.{u, u} B S hS (Space.representedSpace T₀).1
          (Space.representedSpace T₀).2, IsCompactGeneratorQc P) ∧
      Dqc (Space.representedSpace T₀) 0 := by
  obtain ⟨hqc, hqs, -, -⟩ := AlgebraicSpace.nonVacuity_affine_univ T₀ hT₀
  exact ⟨hqc, hqs, isQcqsHom_id hqc hqs,
    exists_isCompactGeneratorQc _ hqc hqs,
    dqc_of_isZero (isZero_zero _)⟩

/-- `f^!` maps `D^+_qc(X)` into `D^+_qc(Y)` ([GL26, Lemma 5.14]); the hypotheses can be satisfied:
over an affine locally Noetherian base `S`, `𝟙` of the base space is a separated morphism of finite
presentation between Noetherian spaces with a Nagata compactification, and `0 ∈ D^+_qc`; so all
hypotheses of `exists_isGE_upperShriek_obj` hold. -/
theorem exists_isGE_upperShriek_obj_nonVacuity
    [IsAffine S] [IsLocallyNoetherian S] :
    IsNoethSepFpHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
      Nonempty (Duality.Compactification (𝟙 (AlgebraicSpace.baseSpace B S hS))) ∧
      ∃ a : ℤ, (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj.IsGE a := by
  obtain ⟨h1, -, h3⟩ :=
    nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS
  exact ⟨h1, h3, ⟨0, DerivedCategory.TStructure.t.isGE_of_isZero (isZero_zero _) 0⟩⟩

/-- A kernel `E` is quasi-perfect over `Y₂` if and only if its transform preserves perfect complexes
([GL26, Proposition 5.6]); the hypotheses can be satisfied: on an affine space `X = h_{T₀}`, with
`S' = Y₁ = Y₂ = X` and `f₁ = f₂ = 𝟙`, all spaces are quasi-compact and quasi-separated and
`0 ∈ D_qc(X ×_X X)`, so all hypotheses of `isQuasiPerfect_snd_iff_perf_transformOver_obj` hold. -/
theorem isQuasiPerfect_snd_iff_perf_transformOver_obj_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQuasiCompactSpace B S hS (Space.representedSpace T₀).1 ∧
      IsQuasiSeparatedSpace (Space.representedSpace T₀) ∧
      Dqc (pullback (𝟙 (Space.representedSpace T₀)) (𝟙 (Space.representedSpace T₀))) 0 :=
  let h := AlgebraicSpace.nonVacuity_affine_univ T₀ hT₀
  ⟨h.1, h.2.1, dqc_of_isZero (isZero_zero _)⟩

/-- For `E` `f`-quasi-perfect and pseudo-coherent and `P` perfect, `R𝓗om(E, f^×P)` is
`f`-quasi-perfect ([GL26, Lemma 5.10]); the hypotheses can be satisfied: on an affine space
`X = h_{T₀}`, with `f = 𝟙`, `E = 0` and `P = 0`, all hypotheses of
`isQuasiPerfect_sheafHomObj_upperTimes_of_perf` hold. -/
theorem isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ (_ : IsQuasiCompactSpace B S hS (Space.representedSpace T₀).1)
      (_ : IsQuasiSeparatedSpace (Space.representedSpace T₀)),
      IsQcqsHom (𝟙 (Space.representedSpace T₀)) ∧
      IsQuasiPerfect (𝟙 (Space.representedSpace T₀)) 0 ∧
      AlgebraicSpace.IsPseudoCoherent (Space.representedSpace T₀) 0 ∧
      Perf (Space.representedSpace T₀) (zeroQc (Space.representedSpace T₀)).obj := by
  obtain ⟨hqc, hqs, -, -⟩ := AlgebraicSpace.nonVacuity_affine_univ T₀ hT₀
  exact ⟨hqc, hqs, isQcqsHom_id hqc hqs,
    isQuasiPerfect_of_isZero _ (isZero_zero _), isPseudoCoherent_of_isZero (isZero_zero _),
    perf_of_isZero (isZero_zero _)⟩

/-- `E` is `f`-quasi-perfect if and only if `R𝓗om(E, f^×(-))` preserves small coproducts
([GL26, Lemma 5.11]); the hypotheses can be satisfied: on an affine space `X = h_{T₀}`, with
`f = 𝟙`, a coherator `adjY : i ⊣ Q` of `X` exists and `0 ∈ D_qc(X)`, so all hypotheses of
`isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom` hold. -/
theorem isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ (_ : IsQuasiCompactSpace B S hS (Space.representedSpace T₀).1)
      (_ : IsQuasiSeparatedSpace (Space.representedSpace T₀)),
      IsQcqsHom (𝟙 (Space.representedSpace T₀)) ∧
      (∃ Q : D B S hS (Space.representedSpace T₀) ⥤
          (Dqc (Space.representedSpace T₀)).FullSubcategory,
        Nonempty ((Dqc (Space.representedSpace T₀)).ι ⊣ Q)) ∧
      Dqc (Space.representedSpace T₀) 0 := by
  obtain ⟨hqc, hqs, -, -⟩ := AlgebraicSpace.nonVacuity_affine_univ T₀ hT₀
  exact ⟨hqc, hqs, isQcqsHom_id hqc hqs,
    ⟨_, ⟨coheratorAdj _ hqc hqs⟩⟩, dqc_of_isZero (isZero_zero _)⟩

end DCAG.Examples
