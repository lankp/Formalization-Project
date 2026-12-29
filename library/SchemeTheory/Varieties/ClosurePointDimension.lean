/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosurePointDimension/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.Varieties.ComponentDegrees.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Tags.StacksAttribute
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
public import Mathlib.Order.CompletePartialOrder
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation.Base
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.CurveDeltaDimension
public import SchemeTheory.Schemes.CoherentPushforwardCriteria.ClosureSubscheme
public import SchemeTheory.Varieties.TwistedSheaf.Dimension
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Order
public import Mathlib.Topology.Separation.Basic

/-!
# The reduced closure of a non-closed point has dimension at least one

In a Kolmogorov space the closure of a non-closed point has Krull dimension at least one. For `x`
a non-closed point of a scheme `X`, the reduced induced closed subscheme on `closure {x}` has
topological Krull dimension at least one, and when `X` is proper over a field that dimension is a
natural number `d` with `1 ≤ d`.

## Main results

* `AlgebraicGeometry.exists_topologicalKrullDim_eq_natCast_of_isProper`: a nonempty scheme proper
  over a field has a natural-number topological Krull dimension.

## References

* [Stacks Project, Tag 0055](https://stacks.math.columbia.edu/tag/0055)
* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
* [Stacks Project, Tag 0FD8](https://stacks.math.columbia.edu/tag/0FD8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Set TopologicalSpace

universe u

/-! ### The topological statement -/

namespace AlgebraicGeometry

/-! ### A nonempty proper scheme over a field has a natural-number dimension -/

/-- The topological Krull dimension of a nonempty scheme proper over a field is a natural
number. -/
public theorem exists_topologicalKrullDim_eq_natCast_of_isProper (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (hX : Nonempty X) :
    ∃ d : ℕ, topologicalKrullDim X = (d : WithBot ℕ∞) := by
  have htop : topologicalKrullDim X ≠ ⊤ := topologicalKrullDim_ne_top_of_isProper k f
  have hbot : topologicalKrullDim X ≠ ⊥ := by
    rw [Ne, topologicalKrullDim_eq_bot_iff_isEmpty]
    exact fun h ↦ h.false hX.some
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have hm' : m ≠ ⊤ := by rintro rfl; exact htop hm.symm
  exact ⟨m.toNat, by rw [← hm]; exact congrArg _ (ENat.natCast_toNat hm').symm⟩

end AlgebraicGeometry

end
