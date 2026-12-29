/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/Codimension.lean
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
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Codimension of an irreducible closed subset

The codimension of an irreducible closed subset `Y` of a topological space `X` is the coheight
of `Y` in the poset of irreducible closed subsets of `X` ordered by inclusion, equivalently the
supremum of the lengths of strict chains `Y = Y₀ ⊊ Y₁ ⊊ … ⊊ Y_e` of irreducible closed subsets
starting with `Y`.

## Main definitions

* `codimension`: the codimension of an irreducible closed subset, valued in `ℕ∞`.

## Main results

* `codimension_eq_coheight`: `codimension` agrees with `Order.coheight`.
-/

@[expose] public section

open TopologicalSpace

/-- **Stacks 02I3**.
The codimension of an irreducible closed subset `Y` of a topological space `X`, defined as the
coheight of `Y` in the poset of irreducible closed subsets of `X` ordered by inclusion. This
equals the supremum of the lengths of strict chains `Y = Y₀ ⊊ Y₁ ⊊ … ⊊ Y_e` of irreducible
closed subsets starting with `Y`. -/
@[stacks 02I3, ega "0 14.2.1" "codim of irreducible Z", sga "1 II 5.9"]
noncomputable def codimension {X : Type*} [TopologicalSpace X]
    (Y : IrreducibleCloseds X) : ℕ∞ :=
  Order.coheight Y

/-- `codimension Y` is by definition the coheight of `Y` in the poset of irreducible closed
subsets. -/
theorem codimension_eq_coheight {X : Type*} [TopologicalSpace X]
    (Y : IrreducibleCloseds X) :
    codimension Y = Order.coheight Y := rfl
