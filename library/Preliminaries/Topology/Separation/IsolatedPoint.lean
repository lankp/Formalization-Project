/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Separation/IsolatedPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.Defs.Basic

/-!
# Isolated points

## Main definitions

* `IsIsolatedPoint`: a point `x` such that `{x}` is open.

## References

* [Stacks Project, Tag 06RM](https://stacks.math.columbia.edu/tag/06RM)
-/

@[expose] public section

/-- A point `x` of a topological space is isolated if `{x}` is open. -/
@[stacks 06RM]
def IsIsolatedPoint {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  IsOpen ({x} : Set X)

/-- A point `x` is isolated if and only if `{x}` is open. -/
theorem isIsolatedPoint_iff {X : Type*} [TopologicalSpace X] (x : X) :
    IsIsolatedPoint x ↔ IsOpen ({x} : Set X) := Iff.rfl
