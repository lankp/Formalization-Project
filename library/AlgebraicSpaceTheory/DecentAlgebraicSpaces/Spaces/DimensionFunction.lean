/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DimensionFunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionAtPoint
public import Mathlib.Topology.LocallyConstant.Algebra
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Topology.Dimension.DimensionFunction
public import Preliminaries.Topology.Dimension.DimensionFunctionDifference
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import SchemeTheory.Descent.Germ.TranscendenceDegreeFinite

/-!
# Being a dimension function is a local property

## Main results

* `TopologicalSpace.exists_dimensionFunction_of_cover`: a function that is a dimension function on
  an open neighborhood of every point is a dimension function.

## References

* [Stacks Project, Tag 02I9](https://stacks.math.columbia.edu/tag/02I9)
-/

@[expose] public section

open CategoryTheory

universe u

namespace TopologicalSpace

/-- If every point of `X` has an open neighborhood `U` on which `δ` is a dimension function, then
`δ` is a dimension function on `X`. -/
theorem exists_dimensionFunction_of_cover {X : Type*} [TopologicalSpace X] (δ : X → ℤ)
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ d : DimensionFunction U, ∀ y : U, d y = δ y.1) :
    ∃ d : DimensionFunction X, ∀ x : X, d x = δ x := by
  rw [exists_dimensionFunction_iff]
  refine ⟨fun x y hxy hne ↦ ?_, fun x y himm ↦ ?_⟩
  · obtain ⟨U, hU, hyU, d, hd⟩ := h y
    have hxU : x ∈ U := hxy.mem_open hU hyU
    have hs : (⟨x, hxU⟩ : U) ⤳ ⟨y, hyU⟩ := Topology.IsInducing.subtypeVal.specializes_iff.1 hxy
    have hlt := d.strictAnti_specializes hs fun he ↦ hne (congrArg Subtype.val he)
    rwa [hd, hd] at hlt
  · obtain ⟨U, hU, hyU, d, hd⟩ := h y
    have hstep := d.step_immediate (himm.subtype_of_isOpen hU hyU)
    rwa [hd, hd] at hstep

end TopologicalSpace

end
