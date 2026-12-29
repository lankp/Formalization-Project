/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Constructible/IrreducibleMeet.lean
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
public import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite unions of locally closed subsets meeting an irreducible set

For an irreducible subset `Z` of a topological space `X` and a subset `E` that is a finite
union of locally closed subsets, the intersection `E ∩ Z` contains an open dense subset of
`Z` exactly when it is dense in `Z`, and — if `Z` has a generic point `ξ` — exactly when
`ξ ∈ E`.

## Main results

* `irreducible_subset_finite_iUnion_closed`: an irreducible set contained in a finite union
  of closed sets is contained in one of them.
-/

@[expose] public section

open Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- An irreducible subset contained in a finite union of closed sets is
contained in one of them. -/
@[ega "0 2.1.7" "more general"]
lemma irreducible_subset_finite_iUnion_closed
    {Y : Type*} [TopologicalSpace Y] {Z : Set Y} (hZ : IsIrreducible Z)
    {n : ℕ} (F : Fin n → Set Y) (hF : ∀ i, IsClosed (F i))
    (hsub : Z ⊆ ⋃ i, F i) :
    ∃ i, Z ⊆ F i := by
  classical
  let t : Finset (Set Y) := Finset.univ.image F
  obtain ⟨z, hz, hZz⟩ := isIrreducible_iff_sUnion_isClosed.mp hZ t
    (by
      intro z hz
      simp only [Finset.mem_image, Finset.mem_univ, true_and, t] at hz
      obtain ⟨i, rfl⟩ := hz
      exact hF i)
    (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hx)
      exact ⟨F i, by simp [t], hi⟩)
  simp only [Finset.mem_image, Finset.mem_univ, true_and, t] at hz
  obtain ⟨i, rfl⟩ := hz
  exact ⟨i, hZz⟩
