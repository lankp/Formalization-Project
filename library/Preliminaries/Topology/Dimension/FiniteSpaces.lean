/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/FiniteSpaces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Preliminaries.Tags.StacksAttribute

/-!
# Finite spaces of prescribed Krull dimension (Stacks 0057)

Stacks 0057 exhibits, for each `n`, a topological space with `n + 1` points and Krull
dimension `n`. For `n = 1` this is the two-point space `{s, η}` whose open sets are `∅`,
`{η}` and `{s, η}`; in general one takes a chain of `n + 1` points in which the open sets
are the upper sets.

That topology is Mathlib's `Topology.upperSet`, the topology on a preorder whose open sets
are exactly the upper sets, so the space of the tag is `Fin (n + 1)` carrying
`Topology.upperSet`. Everything then follows from the Mathlib API of the mixin class
`Topology.IsUpperSet`, which is the assertion that a given topology is that one.

The dimension computation is an order isomorphism. In the upper-set topology on a finite
linear order the closed sets are the lower sets, so the irreducible closed subsets are
precisely the intervals `Set.Iic k = closure {k}`, and `k ↦ Set.Iic k` is an order
isomorphism `X ≃o TopologicalSpace.IrreducibleCloseds X`. Hence the topological Krull
dimension of `X` — the order-theoretic Krull dimension of its poset of irreducible closed
subsets — is the order-theoretic Krull dimension of `X` itself, which for `Fin (n + 1)` is
`n` (`Order.krullDim_fin`).
-/

@[expose] public section

open TopologicalSpace

/-- The Krull dimension of the linear order `Fin (n + 1)` is `n`: the identity is a strictly
increasing series of length `n`, and no series can be longer than the cardinality allows. -/
theorem Order.krullDim_fin (n : ℕ) : Order.krullDim (Fin (n + 1)) = (n : WithBot ℕ∞) := by
  refine le_antisymm (iSup_le fun p => ?_)
    (Order.le_krullDim_iff.mpr ⟨⟨n, id, fun i => i.castSucc_lt_succ⟩, rfl⟩)
  have hlt : p.length < n + 1 := by simpa using p.length_lt_card
  exact Nat.mono_cast (Nat.lt_succ_iff.mp hlt)
