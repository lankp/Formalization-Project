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
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.RelativelyQuasiPerfect.Preservation
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.TensorComparisonIso
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.UpperShriekPullbackPerfect

/-!
# Non-vacuity of GL26 Proposition 5.12 for perfect `B`, and of the dualizability of perfect objects

Non-vacuity for `isIso_tensorComparisonQc_of_perf`
(`RelativelyQuasiPerfect/UpperShriekPullbackPerfect.lean`; GL26 Proposition 5.12,
`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`) and for
`Mates.exactPairingD`, `Mates.exactPairingDqc`
(`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Dualizable.lean`).

`isIso_tensorComparisonQc_of_perf_nonVacuity`: on an affine space `X = h_{T₀}` (quasi-compact and
quasi-separated), the identity satisfies the hypotheses of Stacks 0E55
(`isQcqsHom_id`), a coherator of `X` exists (Stacks 0CR4, `coheratorAdj`),
and the zero object of `D_qc(X)` is perfect; so all hypotheses of `isIso_tensorComparisonQc_of_perf`
(with `E`, `G` arbitrary objects of `D_qc(X)`, e.g. zero) and of `exactPairingDqc` hold.

## Main results

* `DCAG.Examples.isIso_tensorComparisonQc_of_perf_nonVacuity`: non-vacuity of Proposition
  5.12 for perfect `B`.
* `DCAG.Examples.isIso_tensorComparisonQc_structureObj_nonVacuity`: non-vacuity of
  Proposition 5.12 at the structure sheaf.

## References

* [GL26] Proposition 5.12.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0CR4, 0E55.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

open ZeroObject

namespace DCAG.Examples

open DCAG.RelativelyQuasiPerfect

open DCAG.AlgebraicSpace

open DCAG.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Proposition 5.12 for perfect `B`, non-vacuity**: on an affine space `X = h_{T₀}`, with
`f = 𝟙`, the morphism satisfies `IsQcqsHom`, a coherator of `X` exists, and `B = 0 ∈ D_qc(X)` is
perfect; so all hypotheses of `isIso_tensorComparisonQc_of_perf` (and of `Mates.exactPairingDqc`)
hold. -/
theorem isIso_tensorComparisonQc_of_perf_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQcqsHom (𝟙 (Space.representedSpace T₀)) ∧
      (∃ Q : D B S hS (Space.representedSpace T₀) ⥤
          (Dqc (Space.representedSpace T₀)).FullSubcategory,
        Nonempty ((Dqc (Space.representedSpace T₀)).ι ⊣ Q)) ∧
      Perf (Space.representedSpace T₀) (zeroQc (Space.representedSpace T₀)).obj := by
  obtain ⟨hqc, hqs, h1, h2, -⟩ :=
      isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity T₀
      hT₀
  exact ⟨h1, h2, perf_of_isZero (isZero_zero _)⟩

/-- **Non-vacuity of Proposition 5.12 at the structure sheaf**: on an affine `X = h_{T₀}` with
`f = 𝟙`, `IsQcqsHom` holds, a coherator exists, `E = 𝒪_X` is `𝟙`-quasi-perfect and `B = 𝒪_X` is
perfect. -/
theorem isIso_tensorComparisonQc_structureObj_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQcqsHom (𝟙 (Space.representedSpace T₀)) ∧
      (∃ Q : D B S hS (Space.representedSpace T₀) ⥤
          (AlgebraicSpace.Dqc (Space.representedSpace T₀)).FullSubcategory,
        Nonempty ((AlgebraicSpace.Dqc (Space.representedSpace T₀)).ι ⊣ Q)) ∧
      RelativelyPerfect.IsQuasiPerfect (𝟙 (Space.representedSpace T₀))
        (IntegralTransform.structureObj (Space.representedSpace T₀)) ∧
      AlgebraicSpace.Perf (Space.representedSpace T₀)
        (IntegralTransform.structureObj (Space.representedSpace T₀)) := by
  obtain ⟨h₁, h₂, -⟩ := isIso_tensorComparisonQc_of_perf_nonVacuity T₀ hT₀
  refine ⟨h₁, h₂, ⟨IntegralTransform.dqc_structureObj _, fun P hP ↦ ?_⟩, perf_structureObj _⟩
  exact RingedSite.IsPerfect.of_iso _ hP
    ((derivedModulePushforwardIdIso B S hS _).app _ ≪≫
      (IntegralTransform.tensorLeftUnitor (X := Space.representedSpace T₀)).app P).symm

end DCAG.Examples
