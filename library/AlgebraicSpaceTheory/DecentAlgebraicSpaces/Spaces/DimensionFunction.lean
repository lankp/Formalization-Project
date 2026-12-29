/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DimensionFunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Germ.TranscendenceDegreeFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import Preliminaries.Topology.Dimension.DimensionFunction
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction

/-!
# Recognising a dimension function: locality, and descent along a specializing surjection

Being a dimension function is a local property: a function which is a dimension function on an
open neighbourhood of every point is a dimension function. It also descends along a continuous,
surjective, specializing map: if `δ ∘ g` is a dimension function then so is `δ`. The map on
points of a finite surjective morphism of algebraic spaces is such a map, which gives the
geometric form of the descent, Stacks 0ED9, with no decency or local Noetherianity hypotheses.

## Main results

* `TopologicalSpace.exists_dimensionFunction_of_cover`: a function that is a dimension
  function on an open neighbourhood of every point is a dimension function.

## Implementation notes

The statements are phrased with the conclusion `∃ d : DimensionFunction X, ∀ x, d x = δ x`,
which `TopologicalSpace.exists_dimensionFunction_iff` (Stacks 02I9) converts into the two
defining conditions.

## References

* [Stacks Project, Tag 02I9](https://stacks.math.columbia.edu/tag/02I9)
* [Stacks Project, Tag 02IB](https://stacks.math.columbia.edu/tag/02IB)
* [Stacks Project, Tag 02IC](https://stacks.math.columbia.edu/tag/02IC)
* [Stacks Project, Tag 0414](https://stacks.math.columbia.edu/tag/0414)
* [Stacks Project, Tag 0415](https://stacks.math.columbia.edu/tag/0415)
* [Stacks Project, Tag 0ED9](https://stacks.math.columbia.edu/tag/0ED9)
* [Stacks Project, Tag 0EDN](https://stacks.math.columbia.edu/tag/0EDN)
-/

@[expose] public section

open CategoryTheory

universe u

namespace TopologicalSpace

/-! ### Being a dimension function is local -/

/-- If every point of `X` has an open neighbourhood `U` on which `δ` restricts to a dimension
function of the subspace `U`, then `δ` is a dimension function on `X`. -/
theorem exists_dimensionFunction_of_cover {X : Type*} [TopologicalSpace X] (δ : X → ℤ)
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ d : DimensionFunction U, ∀ y : U, d y = δ y.1) :
    ∃ d : DimensionFunction X, ∀ x : X, d x = δ x := by
  rw [exists_dimensionFunction_iff]
  refine ⟨fun x y hxy hne => ?_, fun x y himm => ?_⟩
  · obtain ⟨U, hU, hyU, d, hd⟩ := h y
    have hxU : x ∈ U := hxy.mem_open hU hyU
    have hlt := d.strictAnti_specializes
      (Topology.IsInducing.subtypeVal.specializes_iff.mp
        (show ((⟨x, hxU⟩ : U) : X) ⤳ ((⟨y, hyU⟩ : U) : X) from hxy))
      (fun he => hne (congrArg Subtype.val he))
    rwa [hd, hd] at hlt
  · obtain ⟨U, hU, hyU, d, hd⟩ := h y
    have hstep := d.step_immediate (himm.subtype_of_isOpen hU hyU)
    rwa [hd, hd] at hstep

end TopologicalSpace

end
