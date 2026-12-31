/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Nagata.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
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
import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.CommutativeAlgebra.Nagata.Defs

/-!
# Japanese and Nagata schemes

## Main definitions

* `IsJapaneseScheme`: an integral scheme in which every point has an affine open neighbourhood with
  a Japanese ring of sections.
* `IsNagataScheme`: a scheme in which every point has an affine open neighbourhood with a Nagata
  ring of sections.

## References

* [Stacks Project, Tag 033S](https://stacks.math.columbia.edu/tag/033S)
-/

@[expose] public section

open AlgebraicGeometry

universe u

/-- An integral scheme `X` is *Japanese* if every point has an affine open neighbourhood `U` such
that the domain `𝒪_X(U)` is a Japanese ring. -/
@[stacks 033S "Japanese scheme"]
def IsJapaneseScheme (X : Scheme.{u}) [IsIntegral X] : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, ∃ hx : x ∈ U.val,
    haveI : Nonempty U.val := ⟨⟨x, hx⟩⟩
    haveI : IsDomain Γ(X, U.val) := IsIntegral.component_integral U.val
    IsJapaneseRing Γ(X, U.val)

/-- A scheme `X` is *Nagata* if every point has an affine open neighbourhood `U` such that `𝒪_X(U)`
is a Nagata ring. -/
@[stacks 033S "Nagata scheme"]
def IsNagataScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧ IsNagataRing Γ(X, U.val)
