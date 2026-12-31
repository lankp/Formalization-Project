/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Defs.Basic

/-!
# Curves over a field

A curve over a field is a variety whose underlying space has Krull dimension one.

## Main definitions

* `AlgebraicGeometry.IsCurve`: the property of a scheme over a field to be a curve.

## Main results

* `AlgebraicGeometry.isCurve_iff`: a curve is the same as a variety of dimension one.

## References

* [Stacks Project, Tag 0A23](https://stacks.math.columbia.edu/tag/0A23)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **[Stacks, Tag 0A23]** A curve over a field is a variety of Krull dimension one. See also [EGA,
II 7.4.2]. -/
@[stacks 0A23, stacks 03RE "the curve clause"]
class IsCurve (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) : Prop
    extends IsVariety k f where
  topologicalKrullDim_eq_one : topologicalKrullDim X = 1

/-- A scheme over a field is a curve if and only if it is a variety of Krull dimension one. -/
@[simp] theorem isCurve_iff (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) :
    IsCurve k f ↔ IsVariety k f ∧ topologicalKrullDim X = 1 :=
  ⟨fun h ↦ ⟨h.toIsVariety, h.topologicalKrullDim_eq_one⟩,
    fun ⟨hv, hd⟩ ↦ { toIsVariety := hv, topologicalKrullDim_eq_one := hd }⟩

end AlgebraicGeometry
