/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/Criteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Henselian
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
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Identities
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Criteria for a local ring to be henselian

## Main results

* `henselianLocalRing_of_isAdicComplete_maximalIdeal`: a complete local ring is henselian.

## References

* [Stacks Project, Tag 04GM](https://stacks.math.columbia.edu/tag/04GM)
-/

@[expose] public section

open Polynomial IsLocalRing

-- ===== merged from DCAG.Ch10.Sec153.Tag04GM =====

/-- A complete local ring is Henselian: `IsAdicComplete.henselianRing` provides
the lifting property, and we transport the simple-root hypothesis along
`Ideal.Quotient.mk`. -/
@[stacks 04GM,
  ega "IV 18.5.14" "local case",
  ega "IV 18.5.16" "special case",
  sga "3 X 4.0" "partial"]
theorem henselianLocalRing_of_isAdicComplete_maximalIdeal
    (R : Type*) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] :
    HenselianLocalRing R :=
  .mk fun f hf a₀ ha₀ ha₀' =>
    (IsAdicComplete.henselianRing R _).is_henselian f hf a₀ ha₀
      (ha₀'.map (Ideal.Quotient.mk _))

-- ===== merged from DCAG.Ch10.Sec153.Tag06RR =====

open Polynomial

-- ===== merged from DCAG.Ch10.Sec153.Tag06RS =====

@[expose] public section
