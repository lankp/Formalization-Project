/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/NowhereDense/FiniteUnion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
public import Mathlib.SetTheory.ZFC.PSet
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

/-!
# Finite unions of nowhere dense sets

The union of a finite collection of nowhere dense subsets of a topological space is nowhere
dense, in binary, `Finset`-indexed and unindexed form.

## Main results

* `isNowhereDense_iff_interior_closure_eq_empty`: `IsNowhereDense A` is equivalent to
  `interior (closure A) = ∅`.
* `isNowhereDense_finite_union`: `⋃ i ∈ s, A i` is nowhere dense for a `Finset` `s` when each
  `A i` is.
-/

@[expose] public section

/-- `IsNowhereDense A` unfolds to `interior (closure A) = ∅`. -/
theorem isNowhereDense_iff_interior_closure_eq_empty
    {X : Type*} [TopologicalSpace X] (A : Set X) :
    IsNowhereDense A ↔ interior (closure A) = ∅ :=
  Iff.rfl

/-- Indexed finite union: if each `A i` for `i ∈ s` is nowhere dense, then
`⋃ i ∈ s, A i` is nowhere dense. -/
theorem isNowhereDense_finite_union {X : Type*} [TopologicalSpace X]
    {ι : Type*} (s : Finset ι) (A : ι → Set X)
    (h : ∀ i ∈ s, IsNowhereDense (A i)) :
    IsNowhereDense (⋃ i ∈ s, A i) := by
  exact IsNowhereDense.biUnion h
