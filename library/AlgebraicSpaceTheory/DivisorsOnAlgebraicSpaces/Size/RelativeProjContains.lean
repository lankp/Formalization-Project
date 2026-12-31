/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/RelativeProjContains.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjFlat.GradedPieces
public import Preliminaries.SetTheory.Affine
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import Preliminaries.SetTheory.Proj
public import SchemeTheory.Divisors.RelativeProjFlat.Basic

/-!
# The relative `Proj` lies in the big fppf site

The relative projective spectrum of a quasi-coherent graded `𝒪_S`-algebra lies in a big fppf site
that contains `S`, if one cardinal below the cutoff bounds the graded rings of sections over all
affine opens of `S`.  The cutoff need not be regular, so a bound for each affine open alone does not
suffice.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjSize.contains_relativeProj`: the relative `Proj` lies in the
  site.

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
open DCAG.AlgebraicGeometry.RelativeProjFlat
open DCAG.AlgebraicGeometry.RelativeProjTwistGlue

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjSize

variable (B : BigFppfSite.{u}) {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-- The relative projective spectrum of a quasi-coherent graded `𝒪_S`-algebra `A` lies in the site
`B`, if `S` does and a cardinal `c` below the cutoff of `B` bounds the graded rings of sections of
`A` over all affine opens of `S`. -/
theorem contains_relativeProj (hbase : B.Contains S) {c : Cardinal.{u}} (hc : c < B.cutoff)
    (hsec : ∀ U : S.Opens, IsAffineOpen U → Cardinal.mk (A.sectionRing U) ≤ c) :
    B.Contains (relativeProj A).scheme := by
  have : Nonempty S.affineOpens := ⟨⟨⊥, isAffineOpen_bot S⟩⟩
  have (U : S.affineOpens) : IsOpenImmersion ((relativeProj A).chart U.1 U.2) :=
    isOpenImmersion_chart (relativeProj A) U.1 U.2
  refine B.contains_of_openCover_of_size_le (μ := max S.size (max ℵ₀ c))
    (max_lt hbase (max_lt B.aleph0_lt_cutoff hc))
    (S.mk_affineOpens_le_size.trans (le_max_left _ _))
    (fun U : S.affineOpens ↦ (relativeProj A).chart U.1 U.2)
    (fun x ↦ ⟨(chartCover A (relativeProj A)).idx x, (chartCover A (relativeProj A)).covers x⟩)
    fun U ↦ ?_
  exact ((Scheme.size_Proj_le (A.grading U.1)).trans
    (max_le_max le_rfl (hsec U.1 U.2))).trans (le_max_right _ _)

end DCAG.AlgebraicGeometry.RelativeProjSize

end
