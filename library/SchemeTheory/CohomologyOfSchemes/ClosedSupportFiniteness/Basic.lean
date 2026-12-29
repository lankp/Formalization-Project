/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedSupportFiniteness/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Varieties.CurveTensorEulerUnit.Devissage
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.OverField
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic

/-!
# Finite dimensionality of the cohomology of a module supported on a proper closed subset

Let `X` be a proper scheme over a field `k`. For a coherent module `𝒢'` on a closed subscheme
`i : W ⟶ X` contained in a zero-dimensional closed subset, every `Hⁿ(X, i_* 𝒢')` is a
finite-dimensional `k`-vector space, and so is `Hⁿ(X, 𝒢)` for any `𝒢 ≅ i_* 𝒢'`. On an
irreducible proper curve this gives the finite dimensionality of the cohomology of every coherent
module whose support lies in a proper closed subset and which is pushed forward from a closed
subscheme of that subset.

## Main results

* `topologicalKrullDim_le_of_range_subset`: the source of a closed immersion whose image lies in
  `Z` has dimension at most that of `Z`.
* `isFinite_of_isProper_of_topologicalKrullDim_le_zero`: a proper morphism out of a
  zero-dimensional scheme is finite.

## References

* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 01YH](https://stacks.math.columbia.edu/tag/01YH)
* [Stacks Project, Tag 02OH](https://stacks.math.columbia.edu/tag/02OH)
* [Stacks Project, Tag 087T](https://stacks.math.columbia.edu/tag/087T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

universe u

/-! ### The dimension of the source of a closed immersion -/

/-- The source of a closed immersion whose image lies in `Z` has dimension at most that of `Z`. -/
theorem topologicalKrullDim_le_of_range_subset {W X : Scheme.{u}} (i : W ⟶ X)
    [IsClosedImmersion i] (Z : Set X) (hrange : Set.range i.base ⊆ Z) :
    topologicalKrullDim (W : Type u) ≤ topologicalKrullDim Z := by
  have hcomp : Topology.IsInducing
      ((Subtype.val : Z → X) ∘ fun w : (W : Type u) => (⟨i.base w, hrange ⟨w, rfl⟩⟩ : Z)) :=
    (IsClosedImmersion.isClosedEmbedding i).isEmbedding.isInducing
  exact (Topology.IsInducing.subtypeVal.of_comp_iff.mp hcomp).topologicalKrullDim_le

/-! ### Finiteness over the base from the dimension of the source -/

/-- A proper morphism out of a zero-dimensional scheme is finite. -/
theorem isFinite_of_isProper_of_topologicalKrullDim_le_zero {W Y : Scheme.{u}} (g : W ⟶ Y)
    [IsProper g] (hdim : topologicalKrullDim (W : Type u) ≤ 0) : IsFinite g :=
  isFinite_of_isProper_of_forall_topologicalKrullDim_fiber_le_zero g fun y => by
    simpa using le_trans (le_trans (g.fiberHomeo y).isInducing.topologicalKrullDim_le
      (topologicalKrullDim_subspace_le _ _)) hdim

end AlgebraicGeometry

end
