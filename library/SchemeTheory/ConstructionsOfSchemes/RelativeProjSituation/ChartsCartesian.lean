/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/ChartsCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.MapBaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.SituationData
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.Descent

/-!
# Tag 01NO for a situation

`DCAG.RelativeProj.Situation.ChartsCartesian` is the content of Stacks tag 01NO for a relative
`Proj` situation: for affine opens `U ≤ V` of the base, the irrelevant ideal of `𝒜(U)` is covered
by that of `𝒜(V)`, and the comparison morphism `Proj 𝒜(U) ⟶ Proj 𝒜(V)` is an open immersion onto
the part of `Proj 𝒜(V)` lying over `U`. `DCAG.RelativeProj.Situation.chartsCartesian` proves it
for every situation.

`DCAG.RelativeProj.Situation.ChartsCartesian.of_isPullback` derives the same condition from
three statements about rings read through `Spec`:

* that the irrelevant ideal of `𝒜(U)` is covered by that of `𝒜(V)`;
* that `Spec (𝒜(U)₀)` is the base change of `Spec (𝒜(V)₀)` along `U ⟶ V`;
* that `Spec (Away 𝒜(U) (f a))` is the base change of `Spec (Away 𝒜(V) a)` along
  `Spec (𝒜(U)₀) ⟶ Spec (𝒜(V)₀)` for every homogeneous `a` of positive degree
  (`DCAG.Proj.IsBaseChangeOnCharts`).

## Main definitions

* `DCAG.RelativeProj.Situation.chartZero` is the structure morphism
  `Spec (𝒜(U)₀) ⟶ U` of a chart, so that the chart morphism
  `DCAG.RelativeProj.chartToOpen` factors as `Proj 𝒜(U) ⟶ Spec (𝒜(U)₀) ⟶ U`.

## Main results

* `DCAG.RelativeProj.Situation.chartsCartesian`: **Tag 01NO for every situation.**

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal Graded

universe u

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u})

/-! ### Tag 01NO for every situation, from the chart descent -/

/-- **Tag 01NO for every relative `Proj` situation.** For every inclusion `U ≤ V` of affine opens
of the base, the irrelevant ideal of `𝒜(U)` is covered by that of `𝒜(V)`, and the resulting
comparison morphism `Proj 𝒜(U) ⟶ Proj 𝒜(V)` is an open immersion onto the part of `Proj 𝒜(V)`
lying over `U`. -/
public theorem chartsCartesian : s.ChartsCartesian where
  irrelevant_le {U V} h := irrelevant_le_map_gradedSectionRestriction s U.1 V.1 h U.2 V.2
  isOpenImmersion_map {U V} h := isOpenImmersion_projInclusionMap s h U.2 V.2
  opensRange_map {U V} h := projInclusionToOpen_preimage_eq_opensRange s h U.2 V.2

end DCAG.RelativeProj.Situation

end
