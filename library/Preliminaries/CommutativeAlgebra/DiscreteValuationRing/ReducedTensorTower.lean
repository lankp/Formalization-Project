/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DiscreteValuationRing/ReducedTensorTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Functoriality of reduced tensor products

This file contains the canonical maps needed when comparing the reduced composita occurring in
Tags 09EQ and 0GLR.  Importantly, no assertion is made that reduction commutes with a further
tensor product: that assertion is false without additional hypotheses in the inseparable,
nonexcellent case.

## Main definitions

* `ReducedTensorTower.Reduction`: The reduction `A ⧸ nilradical A` of a commutative ring.

## Implementation notes

The content is pure commutative algebra — reductions of rings, and the functoriality of the
reduction of a tensor product — and mentions no valuation theory. It lives under
`RingTheory/DiscreteValuationRing/` because that is where its consumers are: the reduced
composita of Tags 09EQ, 0GLR and 09II. Nothing here is derived-categorical.

This module depends on Mathlib alone, and on three specific files rather than on a
whole-library import: the three imports above supply `Ideal.Quotient.mk`, `Ideal.quotientMapₐ`,
`Ideal.quotientEquivAlg`, `nilradical` and the `⧸` notation.
-/

@[expose] public section

open scoped TensorProduct

namespace ReducedTensorTower

universe uR uA uB uC uD

/-- The reduction of a commutative ring. -/
public abbrev Reduction (A : Type uA) [CommRing A] := A ⧸ nilradical A

end ReducedTensorTower

namespace IsDiscreteValuationRing

namespace ReducedTensorTower

-- Compatibility aliases for the valuation-theory namespace used by older consumers.
export _root_.ReducedTensorTower
  (Reduction)

end ReducedTensorTower

end IsDiscreteValuationRing
