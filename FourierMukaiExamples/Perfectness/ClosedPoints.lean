/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Perfectness.ClosedPoints

/-!
# Perfectness at closed points: affine spaces

The hypotheses of [GL26, Lemma 3.9] hold for the space of a non-empty affine scheme and the zero
object.

## Main results

* `FourierMukai.Examples.exists_dbCoh_pull_iff_forall_generalization_nonVacuity`: non-vacuity of
  Lemma 3.9 (`lem:pullback_is_perfect_iff_closed_pt`) and of the closed-point variants of
  Proposition 3.12: a represented affine space `X = h_{T₀}` with a point `z` is quasi-compact and
  quasi-separated, has a closed point `p` (a specialization of `z`,
  `AlgebraicSpace.exists_isClosedPt_mem_closure`), and `E = 0` is in `D^b_qc(X)` and
  pseudo-coherent.

## References

* [GL26] Lemma 3.9.
-/

universe u

namespace FourierMukai.Examples

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
open FourierMukai.Perfectness

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

open CochainComplex.DerivedExtensionScalars ZeroObject FourierMukai.AlgebraicSpace

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of Lemma 3.9** (`lem:pullback_is_perfect_iff_closed_pt`) and of the closed-point
variants of Proposition 3.12: a represented affine space `X = h_{T₀}` with a point `z` is
quasi-compact and quasi-separated, has a closed point `p` (a specialization of `z`,
`AlgebraicSpace.exists_isClosedPt_mem_closure`), and `E = 0` is in `D^b_qc(X)` and pseudo-coherent.
So all
hypotheses of `exists_dbCoh_pull_iff_forall_generalization`, `perf_of_fibreBoundedSomeClosed` and
`perf_of_fibreBoundedClosed` hold (e.g. for `T₀ = Spec k`, a field in the site). -/
theorem exists_dbCoh_pull_iff_forall_generalization_nonVacuity
    (T₀ : BigFppfOver B S hS)
    (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀))
    (z : (BigFppfOver.toScheme B S hS).obj T₀) :
    IsQuasiCompactSpace B S hS (Space.representedSpace T₀).1 ∧
      IsQuasiSeparatedSpace (Space.representedSpace T₀) ∧
      (∃ p : Pts (Space.representedSpace T₀), IsClosedPt p) ∧
      Dbqc (Space.representedSpace T₀) (0 : D B S hS (Space.representedSpace T₀)) ∧
      AlgebraicSpace.IsPseudoCoherent (Space.representedSpace T₀)
        (0 : D B S hS (Space.representedSpace T₀)) := by
  obtain ⟨hqc, hqs, -, -⟩ :=
    AlgebraicSpace.nonVacuity_affine_univ T₀ hT₀
  obtain ⟨p, hp, -⟩ := FourierMukai.AlgebraicSpace.exists_isClosedPt_mem_closure hqc hqs
    ((pointsEquivScheme B S hS T₀).symm z)
  exact ⟨hqc, hqs, ⟨p, hp⟩, Dbqc_of_isZero (isZero_zero _), IsPseudoCoherent_of_isZero (isZero_zero
      _)⟩

end FourierMukai.Examples
