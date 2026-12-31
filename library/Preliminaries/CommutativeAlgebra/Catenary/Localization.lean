/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Catenary/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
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
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.Topology.Dimension.CatenaryAdditive
public import Preliminaries.Tags.StacksAttribute
import SchemeTheory.PropertiesOfSchemes.SchemeTypesAndCatenary.Catenary

/-!
# Catenary rings and catenary orders

## Main results

* `Ring.IsCatenary.isCatenaryOrder`: the primes of a catenary ring form a catenary order.
-/

@[expose] public section

open TopologicalSpace

universe u

namespace Ring

/-- A catenary ring has catenary poset of primes: the two conditions differ only in that
`Ring.IsCatenary` presents a saturated chain as an `LTSeries` all of whose steps cover, and
`Catenary.IsCatenaryOrder` presents it as a `RelSeries` for `⋖`. -/
theorem IsCatenary.isCatenaryOrder {R : Type u} [CommRing R] (hR : IsCatenary R) :
    Catenary.IsCatenaryOrder (PrimeSpectrum R) := by
  intro p q hpq
  obtain ⟨hbound, n, hn⟩ := hR p q hpq
  refine ⟨hbound, ?_⟩
  intro s t hs ht hs' ht'
  let s' : LTSeries (PrimeSpectrum R) := ⟨s.length, s.toFun, fun i ↦ (s.step i).lt⟩
  let t' : LTSeries (PrimeSpectrum R) := ⟨t.length, t.toFun, fun i ↦ (t.step i).lt⟩
  exact (hn s' hs ht s.step).trans (hn t' hs' ht' t.step).symm

end Ring
