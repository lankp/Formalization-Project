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
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtensionAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiAffineFromQuasiAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.Support
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity

/-!
# Points of algebraic spaces: the spectrum of a field

The hypotheses of the statements that a morphism from a field represents the point in its image,
that a morphism from a quasi-affine scheme to a quasi-separated space is quasi-affine, and that the
vanishing of the derived fibre at a point does not depend on the representative ([GL26, Lemmas 2.8,
2.19 and 2.9]), that is of `ofHom_represents_of_mem_range`
(`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Points/Residual.lean`),
`isQuasiAffineHom_of_isQuasiAffine`
(`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/QuasiAffineFromQuasiAffine.lean`) and
`isZero_pull_iff_of_point_eq`
(`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Points/Support.lean`)
are satisfiable.  The witness is the spectrum of
a field `k` (with `Spec k` in the site), over the base `Spec k`.

An affine algebraic space is quasi-separated by AxiomMath's
`IsAffineSpace.isAbsolutelyQuasiSeparated`.

## Main results

* `ofHom_represents_of_mem_range_nonVacuity`: `t = 𝟙 : Spec k ⟶ Spec k` has the one point of
  `Spec k` in its image.
* `isQuasiAffineHom_of_isQuasiAffine_nonVacuity`: `Spec k` is quasi-separated, it is a quasi-affine
  scheme (affine), and `𝟙 : Spec k ⟶ Spec k` is a morphism from it.
* `isZero_pull_iff_of_point_eq_nonVacuity`: `0 ∈ D_qc(Spec k)`, and the tautological point
  represents the one point.

## References

* [GL26] Lemmas 2.8, 2.9 and 2.19.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03BS, 03JX.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Space
open ZeroObject

namespace DCAG.Examples

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (k : Type u) [Field k] (B : BigFppfSite.{u}) (hk : B.Contains (Spec (.of k)))

/-- `Spec k` over itself. -/
abbrev specSpace : AlgebraicSpaces B (Spec (.of k)) hk :=
  fieldSpace hk hk (𝟙 _)

/-- `Spec k` over itself is quasi-separated (an affine scheme). -/
theorem isAbsolutelyQuasiSeparated_specSpace
    :
    IsQuasiSeparatedSpace (specSpace k B hk) :=
  IsAffineSpace.isAbsolutelyQuasiSeparated B _ hk
    ⟨fieldObject hk hk (𝟙 _), inferInstanceAs (IsAffine (Spec (.of k))), ⟨Iso.refl _⟩⟩

/-- **Lemma 2.8, non-vacuity**: the point `[𝟙]` lies in the image of `𝟙 : Spec k ⟶ Spec k`, so the
hypotheses of `ofHom_represents_of_mem_range` hold. -/
theorem ofHom_represents_of_mem_range_nonVacuity :
    (tautological hk hk (𝟙 _)).point ∈ Set.range (ptsMap (𝟙 (specSpace k B hk))) := by
  have h : Set.range (ptsMap (𝟙 (specSpace k B hk))) = {(tautological hk hk (𝟙 _)).point} := by
    rw [range_ptsMap, pts_fieldSpace_eq hk hk (𝟙 _) (ofHom (𝟙 (specSpace k B hk))).point]
  rw [h]
  exact Set.mem_singleton _

/-- **Lemma 2.19, non-vacuity**: `Spec k` is quasi-separated and a quasi-affine scheme, so
`𝟙 : Spec k ⟶ Spec k` satisfies the hypotheses of `isQuasiAffineHom_of_isQuasiAffine`. -/
theorem isQuasiAffineHom_of_isQuasiAffine_nonVacuity
    :
    IsQuasiSeparatedSpace (specSpace k B hk) ∧
      Scheme.IsQuasiAffine ((BigFppfOver.toScheme B _ hk).obj (fieldObject hk hk (𝟙 _))) ∧
      Nonempty (yonedaSpace B _ hk (fieldObject hk hk (𝟙 _)) ⟶ specSpace k B hk) :=
  ⟨isAbsolutelyQuasiSeparated_specSpace k B hk,
    inferInstanceAs (Scheme.IsQuasiAffine (Spec (.of k))), ⟨𝟙 _⟩⟩

/-- **Lemma 2.9 (independence), non-vacuity**: `0 ∈ D_qc(Spec k)`, and the tautological point `x` of
`Spec k` satisfies `x.point = x.point`; so the hypotheses of `isZero_pull_iff_of_point_eq` hold
(with `x = y`). -/
theorem isZero_pull_iff_of_point_eq_nonVacuity :
    Dqc (specSpace k B hk) 0 ∧
      (tautological hk hk (𝟙 _)).point = (tautological hk hk (𝟙 (Spec (.of k)))).point :=
  ⟨dqc_of_isZero (isZero_zero _), rfl⟩

end DCAG.Examples
