/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedSupportFiniteness/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.OverField
public import SchemeTheory.CohomologyOfSchemes.DerivedPushforward.Basic
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Devissage

/-!
# Proper morphisms with source of dimension zero

A closed subscheme has at most the dimension of a set that contains it.  A proper morphism with
source of dimension zero is finite.

## Main results

* `topologicalKrullDim_le_of_range_subset`, `isFinite_of_isProper_of_topologicalKrullDim_le_zero`:
  these statements.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 02OG
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

universe u

/-! ### Dimension -/

/-- Let `i : W ⟶ X` be a closed immersion with image in `Z`.  Then `dim W ≤ dim Z`. -/
theorem topologicalKrullDim_le_of_range_subset {W X : Scheme.{u}} (i : W ⟶ X)
    [IsClosedImmersion i] (Z : Set X) (hrange : Set.range i.base ⊆ Z) :
    topologicalKrullDim (W : Type u) ≤ topologicalKrullDim Z := by
  have hcomp : Topology.IsInducing
      ((Subtype.val : Z → X) ∘ fun w : (W : Type u) ↦ (⟨i.base w, hrange ⟨w, rfl⟩⟩ : Z)) :=
    (IsClosedImmersion.isClosedEmbedding i).isEmbedding.isInducing
  exact (Topology.IsInducing.subtypeVal.of_comp_iff.mp hcomp).topologicalKrullDim_le

/-! ### Finiteness -/

/-- A proper morphism with source of dimension zero is finite. -/
theorem isFinite_of_isProper_of_topologicalKrullDim_le_zero {W Y : Scheme.{u}} (g : W ⟶ Y)
    [IsProper g] (hdim : topologicalKrullDim (W : Type u) ≤ 0) : IsFinite g :=
  isFinite_of_isProper_of_forall_topologicalKrullDim_fiber_le_zero g fun y ↦ by
    simpa using le_trans (le_trans (g.fiberHomeo y).isInducing.topologicalKrullDim_le
      (topologicalKrullDim_subspace_le _ _)) hdim

end AlgebraicGeometry
