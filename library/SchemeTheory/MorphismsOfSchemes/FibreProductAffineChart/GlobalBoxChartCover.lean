/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreProductAffineChart/GlobalBoxChartCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.GlobalBoxSectionChart

/-!
# The chart of a pair of affine opens, and the unit maps of a chart

Two pieces of geometry for a Künneth argument on `X ×_S Y`, both independent of any module.

First, when the base `S` is affine every pair of affine opens `U` of `X` and `V` of `Y` is a chart
— take `⊤` for the chart's base open — and the image of that chart is exactly
`pr₁⁻¹U ⊓ pr₂⁻¹V`. So a pair of open coverings of `X` and of `Y` by affine opens gives a covering
of `X ×_S Y` by charts *indexed by the full grid of pairs*. The grid matters: a family of charts
covering `X ×_S Y` need not contain the chart of a mixed pair, and it is exactly the mixed pairs
that a tensor product has to be tested against.

Second, the comparison `Γ(X, U) ⟶ Γ(Spec Γ(X, U), p^*F)` attached to a chart's structure map is
**bijective**, not merely surjective: it is an isomorphism of modules followed by a restriction
between two opens which are equal.

## Main definitions

* `DCAG.FibreProductAffineChart.Chart.ofAffineOpens`: the chart of a pair of affine opens over
  an affine base.

## Implementation notes

`AlgebraicGeometry.Scheme.Modules.homApp_injective_of_iso` is `Iso.hom_inv_id` read through
`congrArg`, exactly as
`DCAG.FibreProductAffineChart.Chart.restrictFunctorIsoPullback_app_inv_hom` is; the composite
`Scheme.Modules.Hom.app (φ ≫ ψ) U` is definitionally the composite of the two apps, and the app
of an identity is the identity, so no further lemma is needed.

Injectivity of the unit comparison is read off
`DCAG.ExternalTensorPullback.modulesPullbackUnitTop_restrictFunctorIsoPullback`, which factors
it as a restriction `Γ(M, U) ⟶ Γ(M, j ''ᵁ ⊤)` followed by the comparison isomorphism. When the
two opens agree the restriction has
`DCAG.ExternalTensorPullback.presheaf_map_map_self` for a left inverse, so the hypotheses are
stated as the two inclusions rather than as an equality of opens — that is how a consumer has
them, from `DCAG.FibreProductAffineChart.Chart.image_fromSpecLeft_top`.

## References

* [Stacks Project, Tag 0G45](https://stacks.math.columbia.edu/tag/0G45)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.FibreProductAffineChart.Chart

open DCAG.ExternalTensorPullback

universe v

variable {X Y S : Scheme.{u}} {a : X ⟶ S} {b : Y ⟶ S}

/-- **The chart of a pair of affine opens over an affine base.** -/
def ofAffineOpens [IsAffine S] {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : IsAffineOpen V) : Chart a b where
  base := ⊤
  left := U
  right := V
  isAffineOpen_base := isAffineOpen_top S
  isAffineOpen_left := hU
  isAffineOpen_right := hV
  le_left := le_top
  le_right := le_top

end DCAG.FibreProductAffineChart.Chart

end
