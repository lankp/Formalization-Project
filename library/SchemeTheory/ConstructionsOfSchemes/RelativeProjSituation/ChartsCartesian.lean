/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/ChartsCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.Descent
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.SituationData

/-!
# `Proj` of a graded algebra over nested affine opens

Let `𝒜` be a quasi-coherent graded algebra over a scheme `S` and `U ≤ V` affine opens. The
irrelevant ideal of `𝒜(U)` is covered by that of `𝒜(V)`, and `Proj 𝒜(U) ⟶ Proj 𝒜(V)` is an open
immersion onto the preimage of `U` [Stacks, Tag 01NO].

## Main results

* `chartsCartesian`: for affine opens `U ≤ V` of the base, the irrelevant ideal of `𝒜(U)` is covered
  by that of `𝒜(V)`, and `Proj 𝒜(U) ⟶ Proj 𝒜(V)` is an open immersion onto the part of `Proj 𝒜(V)`
  over `U`.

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

/-! ### The restriction to an affine open -/

/-- [Stacks, Tag 01NO] For affine opens `U ≤ V` of the base, the irrelevant ideal of `𝒜(U)` is
covered by that of `𝒜(V)`, and `Proj 𝒜(U) ⟶ Proj 𝒜(V)` is an open immersion onto the part of `Proj
𝒜(V)` over `U`. -/
theorem chartsCartesian : s.ChartsCartesian where
  irrelevant_le {U V} h := irrelevant_le_map_gradedSectionRestriction s U.1 V.1 h U.2 V.2
  isOpenImmersion_map {U V} h := isOpenImmersion_projInclusionMap s h U.2 V.2
  opensRange_map {U V} h := projInclusionToOpen_preimage_eq_opensRange s h U.2 V.2

end DCAG.RelativeProj.Situation

end
