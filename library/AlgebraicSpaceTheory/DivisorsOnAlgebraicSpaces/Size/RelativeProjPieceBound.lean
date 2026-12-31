/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/RelativeProjPieceBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Size.RelativeProjContains

/-!
# The relative `Proj` lies in the big fppf site: bounds on the homogeneous pieces

The ring of sections of a graded algebra embeds in the product of its homogeneous pieces, so a
cardinal `c` that bounds each piece bounds the ring by `c ^ ℵ₀`.  Hence bounds on the pieces, one
for each degree, suffice for the relative projective spectrum to lie in the site.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjSize.mk_sectionRing_le_power`: a bound on the homogeneous
  pieces over an open bounds the graded ring of sections by its `ℵ₀`-th power.
* `DCAG.AlgebraicGeometry.RelativeProjSize.contains_relativeProj_of_pieces`: the relative `Proj`
  lies in the site, if one cardinal below the cutoff bounds all pieces over all affine opens.
* `DCAG.AlgebraicGeometry.RelativeProjSize.contains_relativeProj_of_pieces_degreewise`: the same
  with one cardinal for each degree.

## References

* [Stacks Project, Tag 0849](https://stacks.math.columbia.edu/tag/0849)
* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public section

open AlgebraicGeometry Cardinal
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjSize

variable (B : BigFppfSite.{u}) {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-- A cardinal that bounds every homogeneous piece of a graded algebra over an open bounds its
graded ring of sections there by its `ℵ₀`-th power. -/
theorem mk_sectionRing_le_power {c : Cardinal.{u}} (U : S.Opens)
    (hpiece : ∀ n : ℕ, Cardinal.mk (A.sectionPieces U n) ≤ c) :
    Cardinal.mk (A.sectionRing U) ≤ c ^ ℵ₀ := by
  refine (Cardinal.mk_le_of_injective (f := fun (x : A.sectionRing U) n ↦ x n)
    fun x y hxy ↦ DFinsupp.ext fun n ↦ congrFun hxy n).trans ?_
  rw [Cardinal.mk_pi]
  refine (Cardinal.prod_le_prod _ (fun _ ↦ c) hpiece).trans ?_
  simp

/-- The relative projective spectrum of `A` lies in the site `B`, if `S` does and one cardinal below
the cutoff of `B` bounds the sections of every homogeneous piece of `A` over every affine open of
`S`. -/
theorem contains_relativeProj_of_pieces (hbase : B.Contains S) {c : Cardinal.{u}}
    (hc : c < B.cutoff)
    (hpiece : ∀ (n : ℕ) (U : S.Opens), IsAffineOpen U → Cardinal.mk (A.sectionPieces U n) ≤ c) :
    B.Contains (relativeProj A).scheme :=
  contains_relativeProj B A hbase
    (Cardinal.power_lt_of_isStrongPrelimit B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit hc
      B.aleph0_lt_cutoff)
    fun U hU ↦ mk_sectionRing_le_power A U fun n ↦ hpiece n U hU

/-- The relative projective spectrum of `A` lies in the site `B`, if `S` does and for each degree
`n` a cardinal `c n` below the cutoff of `B` bounds the sections of the piece of degree `n` over
every affine open of `S`. -/
theorem contains_relativeProj_of_pieces_degreewise (hbase : B.Contains S) (c : ℕ → Cardinal.{u})
    (hc : ∀ n : ℕ, c n < B.cutoff)
    (hpiece : ∀ (n : ℕ) (U : S.Opens), IsAffineOpen U → Cardinal.mk (A.sectionPieces U n) ≤ c n) :
    B.Contains (relativeProj A).scheme := by
  have hsup : (⨆ n : ULift.{u} ℕ, c n.down) < B.cutoff :=
    Cardinal.iSup_lt_of_lt_cof_ord (α := ULift.{u} ℕ)
      ((Cardinal.mk_le_aleph0 :
        Cardinal.mk (ULift.{u} ℕ) ≤ Cardinal.aleph0).trans_lt B.aleph0_lt_cutoff_cof)
      fun n ↦ hc n.down
  refine contains_relativeProj_of_pieces B A hbase hsup fun n U hU ↦ (hpiece n U hU).trans ?_
  exact le_ciSup Cardinal.bddAbove_of_small (⟨n⟩ : ULift.{u} ℕ)

end DCAG.AlgebraicGeometry.RelativeProjSize

end
