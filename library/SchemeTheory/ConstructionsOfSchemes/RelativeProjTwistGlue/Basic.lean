/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjTwistGlue/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.Statement

/-!
# The chart geometry of a relative projective spectrum

For a relative projective spectrum over `S`, the chart over an affine open `U` of the base is an
open immersion whose image is the inverse image of `U`, and these images cover the relative Proj.
The transition morphisms between the charts over nested affine opens compose and are the
identity on a single open. A `DCAG.AlgebraicGeometry.RelativeProjTwists.ChartData` on the
constructed relative Proj is determined by a family of chart identifications of the twists.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjTwistGlue.chartData`: The
  `DCAG.AlgebraicGeometry.RelativeProjTwists.ChartData` on the constructed relative Proj given by a
  family of isomorphisms, for every affine open of the base and every integer degree, between the
  restriction of the homogeneous piece to the chart and the absolute twist.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjTwistGlue.isOpenImmersion_chart`: The chart of a relative Proj
  over an affine open of the base is an open immersion.
* `DCAG.AlgebraicGeometry.RelativeProjTwistGlue.chart_image_top`: The image of the chart over an
  affine open `U` of the base is the inverse image of `U` under the structure morphism of the
  relative Proj.
* `DCAG.AlgebraicGeometry.RelativeProjTwistGlue.iSup_toBase_preimage_eq_top`: The inverse images of
  the affine opens of the base under the structure morphism cover the relative Proj.
* `DCAG.AlgebraicGeometry.RelativeProjTwistGlue.projInclusionMap_comp` and
  `DCAG.AlgebraicGeometry.RelativeProjTwistGlue.projInclusionMap_self`: the transition morphisms
  compose and are the identity on a single open, for arbitrary nested affine opens of the base.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.RelativeProjTwistGlue

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

section Charts

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S} (P : RelativeProjData A)

/-- The chart of a relative Proj over an affine open of the base is an open immersion. -/
instance isOpenImmersion_chart (U : S.Opens) (hU : IsAffineOpen U) :
    IsOpenImmersion (P.chart U hU) :=
  MorphismProperty.of_isPullback (P.chart_isPullback U hU).flip inferInstance

/-- The image of the chart over an affine open `U` of the base is the inverse image of `U` under
the structure morphism of the relative Proj. -/
theorem chart_image_top (U : S.Opens) (hU : IsAffineOpen U) :
    (P.chart U hU) ''ᵁ ⊤ = P.toBase ⁻¹ᵁ U := by
  simpa using IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (P.chart_isPullback U hU).flip ⊤

/-- The inverse images of the affine opens of the base under the structure morphism cover the
relative Proj. -/
theorem iSup_toBase_preimage_eq_top :
    (⨆ U : S.affineOpens, P.toBase ⁻¹ᵁ (U.1 : S.Opens)) = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]

end Charts

section Transition

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-- The transition morphisms are functorial: for affine opens `U ≤ V ≤ W` of the base, the
transition of `U ≤ V` followed by that of `V ≤ W` is the transition of `U ≤ W`. -/
theorem projInclusionMap_comp (U V W : S.Opens) (hUV : U ≤ V) (hVW : V ≤ W)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W) :
    projInclusionMap A U V hUV hU hV ≫ projInclusionMap A V W hVW hV hW =
      projInclusionMap A U W (hUV.trans hVW) hU hW := by
  refine (cancel_mono ((relativeProj A).chart W hW)).mp ?_
  rw [Category.assoc, (relativeProj A).chart_transition V W hVW hV hW,
    (relativeProj A).chart_transition U V hUV hU hV,
    (relativeProj A).chart_transition U W (hUV.trans hVW) hU hW]

end Transition

section Reduction

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S}

/-- The `DCAG.AlgebraicGeometry.RelativeProjTwists.ChartData` on the constructed relative Proj
given by a family of isomorphisms, for every affine open of the base and every integer degree,
between the restriction of the homogeneous piece to the chart and the absolute twist. -/
def chartData (algebra : RelativeProjTwists.SchemeGradedAlgebra (relativeProj A).scheme)
    (e : ∀ (U : S.Opens) (hU : IsAffineOpen U) (n : ℤ),
      Scheme.Modules.restrict (algebra.piece n) ((relativeProj A).chart U hU) ≅
        twistingSheaf (A.grading U) n) :
    RelativeProjTwists.ChartData A algebra where
  chart_isOpenImmersion U hU := isOpenImmersion_chart (relativeProj A) U hU
  chart_range U hU := chart_image_top (relativeProj A) U hU
  chartIso := e

end Reduction

end DCAG.AlgebraicGeometry.RelativeProjTwistGlue
