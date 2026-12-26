/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.ObjectProperty.IdempotentComplete
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import StacksFrontier.CategoryTheory.Triangulated.Elementary

/-!
# Localizing subcategories are closed under direct summands

A triangulated subcategory that is closed under countable coproducts is closed under direct
summands: a triangulated category with countable coproducts is idempotent complete (Stacks 05QW,
`isIdempotentComplete_of_hasCountableProducts_or_coproducts`).

## Main results

* `CategoryTheory.ObjectProperty.isStableUnderRetracts_of_isClosedUnderCoproducts_nat`

## References

* [Stacks Project, Tag 05QW](https://stacks.math.columbia.edu/tag/05QW)

## Tags

triangulated category, localizing subcategory, idempotent complete
-/

public section

universe w

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (P : ObjectProperty D)
  [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- **Closure under countable coproducts implies closure under direct summands**, for a triangulated
subcategory. -/
theorem isStableUnderRetracts_of_isClosedUnderCoproducts_nat [HasColimitsOfShape (Discrete ℕ) D]
    [P.IsClosedUnderColimitsOfShape (Discrete ℕ)] : P.IsStableUnderRetracts := by
  have : HasColimitsOfShape (Discrete ℕ) P.FullSubcategory := inferInstance
  have := (isIdempotentComplete_of_hasCountableProducts_or_coproducts P.FullSubcategory).2
  exact isStableUnderRetracts_of_isIdempotentComplete P

/-- `isStableUnderRetracts_of_isClosedUnderCoproducts_nat` for a localizing subcategory: one that is
closed under the coproducts of a universe. -/
theorem isStableUnderRetracts_of_isClosedUnderCoproducts [HasCoproducts.{w} D]
    [∀ J : Type w, P.IsClosedUnderColimitsOfShape (Discrete J)] : P.IsStableUnderRetracts := by
  have : HasColimitsOfShape (Discrete ℕ) D :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{w})
  have : P.IsClosedUnderColimitsOfShape (Discrete ℕ) :=
    .of_equivalence (Discrete.equivalence Equiv.ulift.{w})
  exact P.isStableUnderRetracts_of_isClosedUnderCoproducts_nat

end CategoryTheory.ObjectProperty
