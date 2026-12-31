/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Specialization/Lifting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Inseparable
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Lifting generalizations along a map

## Main definitions

* `LiftsGeneralizations`: generalizations lift along a map.

## Main results

* `liftsGeneralizations_iff_generalizingMap`: this is Mathlib's `GeneralizingMap`.

## References

* [Stacks Project, Tag 0063](https://stacks.math.columbia.edu/tag/0063)
-/

@[expose] public section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Generalizations lift along `f : X → Y` if for all `y' ⤳ y` in `Y` and `x` with `f x = y` there
is a generalization `x' ⤳ x` with `f x' = y'`. -/
@[stacks 0063, ega "IV 2.3.4"]
def LiftsGeneralizations (f : X → Y) : Prop :=
  ∀ ⦃x : X⦄ ⦃y' y : Y⦄, f x = y → y' ⤳ y → ∃ x' : X, x' ⤳ x ∧ f x' = y'

/-- Generalizations lift along `f` if and only if `f` is a `GeneralizingMap`. -/
theorem liftsGeneralizations_iff_generalizingMap (f : X → Y) :
    LiftsGeneralizations f ↔ GeneralizingMap f :=
  ⟨fun h _ _ hab ↦ h rfl hab, fun h _ _ _ hfx hsp ↦ h (hfx ▸ hsp)⟩
