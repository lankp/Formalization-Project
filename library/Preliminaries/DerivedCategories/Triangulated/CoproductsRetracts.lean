/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.Categories.ObjectProperty.IdempotentComplete
public import Preliminaries.DerivedCategories.Elementary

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
