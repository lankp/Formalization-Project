/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/DimensionFunctionCatenary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Dimension functions on locally Noetherian sober catenary spaces

Let `X` be a topological space. A *dimension function* on `X` is a map `δ : X → ℤ` that drops
strictly along every non-trivial specialization `x ⤳ y` (i.e. `y ∈ closure {x}` with `x ≠ y`)
and drops by exactly one along every *immediate* specialization, i.e. one admitting no
intermediate point. Such a `δ` need not exist globally, but if `X` is locally Noetherian, sober
and catenary, then every point of `X` has an open neighbourhood carrying a dimension function.

Sobriety (every irreducible closed subset has a *unique* generic point) is the conjunction of
`QuasiSober` (existence) and `T0Space` (uniqueness).

## Main definitions

* `TopologicalSpace.IsLocallyNoetherianSpace`: every point has a Noetherian open neighbourhood.
* `TopologicalSpace.IsImmediateSpecialization`: a non-trivial specialization with no
  intermediate point.
* `TopologicalSpace.DimensionFunction`: a dimension function on a topological space.

## References

* [Stacks Project, Tag 02IC](https://stacks.math.columbia.edu/tag/02IC)
-/

@[expose] public section

namespace TopologicalSpace

/-- A topological space `X` is *locally Noetherian* if every point of `X` has
an open neighbourhood that is Noetherian in the induced subspace topology. -/
@[ega "0 2.2.1", sga "4 VI 2.15"]
def IsLocallyNoetherianSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ NoetherianSpace U

/-- A non-trivial specialization `x ⤳ y` (with `x ≠ y`) is *immediate* if
there is no intermediate point `z`, i.e. no `z` with `x ⤳ z`, `z ⤳ y` and
both `z ≠ x` and `z ≠ y`. -/
def IsImmediateSpecialization {X : Type*} [TopologicalSpace X] (x y : X) : Prop :=
  x ⤳ y ∧ x ≠ y ∧ ∀ z : X, x ⤳ z → z ⤳ y → z = x ∨ z = y

/-- A *dimension function* on a topological space `X` is a function
`δ : X → ℤ` such that:

* (a) for every non-trivial specialization `x ⤳ y` with `x ≠ y`,
      `δ y < δ x`;
* (b) for every immediate specialization `x ⤳ y`, `δ x = δ y + 1`. -/
@[sga "6 X 1.6"]
structure DimensionFunction (X : Type*) [TopologicalSpace X] where
  /-- The underlying function `X → ℤ`. -/
  toFun : X → ℤ
  /-- Property (a): strictly decreasing along non-trivial specializations. -/
  strictAnti_specializes : ∀ ⦃x y : X⦄, x ⤳ y → x ≠ y → toFun y < toFun x
  /-- Property (b): drops by exactly one along immediate specializations. -/
  step_immediate : ∀ ⦃x y : X⦄, IsImmediateSpecialization x y → toFun x = toFun y + 1

/-- A dimension function is applied to points of `X` by writing `δ x` for `δ.toFun x`. -/
instance {X : Type*} [TopologicalSpace X] :
    CoeFun (DimensionFunction X) (fun _ => X → ℤ) :=
  ⟨DimensionFunction.toFun⟩

end TopologicalSpace
