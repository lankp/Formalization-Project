/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjFlat/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjFlat.GradedPieces
public import SchemeTheory.ChowHomologyAndChernClasses.RelativeProj.Flat
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.CommutativeAlgebra.Flat.DirectLimit
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Colimit.Ring
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic

/-!
# The cover of a relative `Proj` by its charts

Let `S` be a scheme and `𝒜` a quasi-coherent graded `𝒪_S`-algebra. The charts of `Proj_S(𝒜)` over
the affine opens of `S` form an open cover.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjFlat.chartCover`

## References

* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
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
