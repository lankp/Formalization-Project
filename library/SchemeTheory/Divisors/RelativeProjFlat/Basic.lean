/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjFlat/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.RelativeProj.Flat
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.AwayFlatOverBase
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjFlat.GradedPieces
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic

/-!
# Flatness of a relative projective spectrum

Let `S` be a scheme and `A` a quasi-coherent graded `𝒪_S`-algebra. If the homogeneous piece `A_n`
is a flat `𝒪_S`-module for all sufficiently large `n`, the structure morphism
`p : Proj_S(A) ⟶ S` is flat.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjFlat.chartCover`: the charts of a relative `Proj` over the
  affine opens of the base, as an open cover.

## Implementation notes

Flatness of a homogeneous piece as an `𝒪_S`-module is `AlgebraicGeometry.IsFlatOver` along the
identity morphism of the base.

## References

* [Stacks Project, Tag 0D4C](https://stacks.math.columbia.edu/tag/0D4C)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 08KT](https://stacks.math.columbia.edu/tag/08KT)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwistGlue

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjFlat

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-- The chart structure morphisms of a relative `Proj`, as an open cover of it: the chart over an
affine open `U` of the base is an open immersion with image the inverse image of `U`, and the
affine opens of the base cover the base. -/
public def chartCover (P : RelativeProjData A) : P.scheme.OpenCover :=
  Scheme.Cover.mkOfCovers S.affineOpens (fun U ↦ AlgebraicGeometry.Proj (A.grading U.1))
    (fun U ↦ P.chart U.1 U.2) (by
      intro x
      obtain ⟨U, hU, hxU, -⟩ :=
        exists_isAffineOpen_mem_and_subset (X := S) (x := P.toBase x) (U := ⊤) (by trivial)
      refine ⟨⟨U, hU⟩, ?_⟩
      have hx : x ∈ P.toBase ⁻¹ᵁ U := hxU
      rw [← chart_image_top P U hU, Scheme.Hom.image_top_eq_opensRange] at hx
      exact hx)
    fun U ↦ isOpenImmersion_chart P U.1 U.2

end DCAG.AlgebraicGeometry.RelativeProjFlat

end
