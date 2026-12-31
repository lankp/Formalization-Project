/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Equidimensional/FlatLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Ring.Star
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
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# The coheight of a prime is the dimension of its quotient

## Main results

* `PrimeSpectrum.coheight_eq_ringKrullDim_quotient`: the coheight of `P` is the Krull dimension of
  `R ⧸ P`.
-/

@[expose] public section

/-- The coheight of a prime `P` is the Krull dimension of `R ⧸ P`. -/
lemma PrimeSpectrum.coheight_eq_ringKrullDim_quotient {R : Type*} [CommRing R]
    (P : PrimeSpectrum R) :
    (Order.coheight P : WithBot ℕ∞) = ringKrullDim (R ⧸ P.asIdeal) := by
  rw [Order.coheight_eq_krullDim_Ici]
  exact (ringKrullDim_quotient _).symm
