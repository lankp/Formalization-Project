/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/RelativeDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Dimension.Krull

/-!
# Relative dimension of a morphism of schemes

A morphism locally of finite type has relative dimension at most `d` at a point if the fibre through
the point has local dimension at most `d` there. It has relative dimension `d` if every nonempty
fibre is equidimensional of dimension `d`.

## Main definitions

* `AlgebraicGeometry.RelativeDimensionLEAt`: relative dimension at most `d` at a point.
* `AlgebraicGeometry.RelativeDimensionLE`: relative dimension at most `d` at every point.
* `AlgebraicGeometry.RelativeDimension`: relative dimension `d`.

## References

* [Stacks Project, Tag 02NJ](https://stacks.math.columbia.edu/tag/02NJ)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A locally finite type morphism `f : X ⟶ S` has relative dimension at most `d` at
`x : X` if the local Krull dimension of the fibre over `f x` at its point corresponding to `x`
is at most `d`. -/
@[stacks 02NJ "part (1)"]
public def RelativeDimensionLEAt {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (d : ℕ) (x : X) : Prop :=
  topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) ≤ (d : WithBot ℕ∞)

/-- A locally finite type morphism has relative dimension at most `d` if it does so at every
point of its source. -/
@[stacks 02NJ "part (2)"]
public abbrev RelativeDimensionLE {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (d : ℕ) : Prop :=
  ∀ x : X, RelativeDimensionLEAt f d x

/-- A locally finite type morphism has relative dimension `d` if every nonempty fibre is
equidimensional and has topological Krull dimension `d`. -/
@[stacks 02NJ "part (3)"]
public def RelativeDimension {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (d : ℕ) : Prop :=
  ∀ s : S, Nonempty (f.fiber s) →
    (TopologicalSpace.Equidimensional (f.fiber s) ∧
      topologicalKrullDim (f.fiber s) = (d : WithBot ℕ∞))

/-- The definition of relative dimension at most `d` at a point. -/
@[simp]
public theorem relativeDimensionLEAt_iff {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (d : ℕ) (x : X) :
    RelativeDimensionLEAt f d x ↔
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) ≤ (d : WithBot ℕ∞) :=
  Iff.rfl

/-- The definition of relative dimension `d`. -/
@[simp]
public theorem relativeDimension_iff {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (d : ℕ) :
    RelativeDimension f d ↔
      ∀ s : S, Nonempty (f.fiber s) →
        (TopologicalSpace.Equidimensional (f.fiber s) ∧
          topologicalKrullDim (f.fiber s) = (d : WithBot ℕ∞)) :=
  Iff.rfl

/-- A global relative-dimension bound holds at each point of the source. -/
public theorem RelativeDimensionLE.at {X S : Scheme.{u}} {f : X ⟶ S}
    [LocallyOfFiniteType f] {d : ℕ} (hf : RelativeDimensionLE f d) (x : X) :
    RelativeDimensionLEAt f d x :=
  hf x

end AlgebraicGeometry
