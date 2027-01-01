/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSpace
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ClosedPoints
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration

/-!
# Perfectness at closed points: affine spaces

For a pseudo-coherent object of `D^b_qc(X)`, `X` quasi-compact and quasi-separated, boundedness of
the derived fibre at a point implies it at all generalizations ([GL26, Lemma 3.9]), and perfectness
can be tested at the closed points.  The hypotheses hold for the space of a non-empty affine scheme
and the zero object.

## Main results

* `DCAG.Examples.exists_dbCoh_pull_iff_forall_generalization_nonVacuity`: a represented affine space
  `X = h_{T₀}` with a point `z` is quasi-compact and
  quasi-separated, has a closed point `p` (a specialization of `z`,
  `AlgebraicSpace.exists_isClosedPt_mem_closure`), and `E = 0` is in `D^b_qc(X)` and
  pseudo-coherent.

## References

* [GL26] Lemma 3.9.
-/

public section

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
  Opposite

attribute [local instance 10000] HasDerivedCategory.standard

open CochainComplex.DerivedExtensionScalars ZeroObject DCAG.AlgebraicSpace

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
  obtain ⟨p, hp, -⟩ := DCAG.AlgebraicSpace.exists_isClosedPt_mem_closure hqc hqs
    ((pointsEquivScheme B S hS T₀).symm z)
  exact ⟨hqc, hqs, ⟨p, hp⟩, dbqc_of_isZero (isZero_zero _), isPseudoCoherent_of_isZero (isZero_zero
      _)⟩

end DCAG.Examples
