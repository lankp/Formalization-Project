/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/FiniteSpaces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Order.KrullDimension

/-!
# The Krull dimension of a finite linear order

## Main results

* `Order.krullDim_fin`: `Fin (n + 1)` has Krull dimension `n`.
-/

@[expose] public section

/-- The Krull dimension of the linear order `Fin (n + 1)` is `n`. -/
theorem Order.krullDim_fin (n : ℕ) : Order.krullDim (Fin (n + 1)) = (n : WithBot ℕ∞) := by
  refine le_antisymm (iSup_le fun p ↦ ?_)
    (Order.le_krullDim_iff.mpr ⟨⟨n, id, fun i ↦ i.castSucc_lt_succ⟩, rfl⟩)
  have hlt : p.length < n + 1 := by simpa using p.length_lt_card
  exact Nat.mono_cast (Nat.lt_succ_iff.mp hlt)
