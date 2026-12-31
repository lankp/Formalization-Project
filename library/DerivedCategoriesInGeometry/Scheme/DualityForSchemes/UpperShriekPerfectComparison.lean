/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekPerfectComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekComparisonCharts

/-!
# The upper shriek functor of a perfect morphism

Let `S` be a Noetherian scheme and `f : X ⟶ Y` a perfect morphism of `FTS S`.  The map
`Lf^* K ⊗ f^! 𝒪_Y ⟶ f^! K` ([Stacks, Tag 0B6T]) is an isomorphism for every `K` in `D⁺_QCoh(𝒪_Y)`.

## Main results

* `DCAG.Duality.isIso_upperShriekCompareWithPullback`: this statement ([Stacks, Tag 0B6U], part
  (e)).

## References

* [Stacks Project, Tag 0B6T](https://stacks.math.columbia.edu/tag/0B6T)
* [Stacks Project, Tag 0B6U](https://stacks.math.columbia.edu/tag/0B6U)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

variable {S : Scheme.{u}} [IsNoetherian S] {X Y : FTS S} (f : X ⟶ Y)

/-- **Stacks Project, Tag 0B6U, part (e).** Let `S` be Noetherian and `f : X ⟶ Y` a perfect
morphism of `FTS S`.  The map `Lf^* K ⊗ f^! 𝒪_Y ⟶ f^! K` is an isomorphism for every `K` in
`D⁺_QCoh(𝒪_Y)` and every compactification of `f`. -/
@[stacks 0B6U "part (e)"]
theorem isIso_upperShriekCompareWithPullback [Perfect f.left]
    (j : CompactificationOf (Over.mk f.left)) (K : quasiCoherentDerivedCategory Y.left)
    (hK : DerivedCategoryB.IsBoundedBelow K.obj) :
    IsIso (upperShriekCompareWithPullbackCanonical f j K) :=
  (isIso_upperShriekCompareWithPullback_iff f j K).2 (isIso_map_comparisonMap_of_perfect f j K hK)

end DCAG.Duality

end
