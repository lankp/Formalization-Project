/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Birational/Dominant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic

/-!
# Birational morphisms are dominant

## Main results

* `AlgebraicGeometry.isDominant_of_genericPoints_subset_range`: a morphism of schemes whose image
  contains the generic points of the target is dominant.
* `AlgebraicGeometry.IsBirational.isDominant`: a birational morphism is dominant.

## References

* [Stacks Project, Tag 01RK](https://stacks.math.columbia.edu/tag/01RK)
* [Stacks Project, Tag 01RP](https://stacks.math.columbia.edu/tag/01RP)
-/

@[expose] public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A morphism of schemes whose image contains the generic points of the target is dominant
([Stacks, Tag 01RK]). -/
@[stacks 01RK]
theorem isDominant_of_genericPoints_subset_range {X S : Scheme.{u}} (f : X ⟶ S)
    (h : genericPoints S ⊆ Set.range f) : IsDominant f :=
  ⟨(dense_iff_closure_eq.mpr (genericPoints.closure (α := S))).mono h⟩

/-- A birational morphism of schemes is dominant ([Stacks, Tag 01RP]). -/
@[stacks 01RP, ega "I 2.2.9" "more general"]
theorem IsBirational.isDominant {X Y : Scheme.{u}} {f : X ⟶ Y} (hf : IsBirational f) :
    IsDominant f :=
  isDominant_of_genericPoints_subset_range f hf.bijOn.surjOn.subset_range

end AlgebraicGeometry
