/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreProductAffineChart/GlobalBoxChartCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.GlobalBoxSectionChart

/-!
# The chart of a pair of affine opens

## Main definitions

* `DCAG.FibreProductAffineChart.Chart.ofAffineOpens`: for an affine scheme `S`, the chart of `X ×_S
  Y` given by affine opens of `X` and `Y`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.FibreProductAffineChart.Chart

open DCAG.ExternalTensorPullback

universe v

variable {X Y S : Scheme.{u}} {a : X ⟶ S} {b : Y ⟶ S}

/-- For an affine scheme `S`, the chart of `X ×_S Y` given by affine opens `U` of `X` and `V` of
`Y`. -/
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
