/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DiscreteValuationRing/ReducedTensorTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# The reduction of a ring

## Main definitions

* `ReducedTensorTower.Reduction`: the quotient `A ⧸ nilradical A` of a commutative ring.
-/

@[expose] public section

namespace ReducedTensorTower

/-- The reduction of a commutative ring. -/
abbrev Reduction (A : Type*) [CommRing A] := A ⧸ nilradical A

end ReducedTensorTower
