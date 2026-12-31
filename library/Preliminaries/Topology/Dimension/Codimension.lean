/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/Codimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module
public import Mathlib.Order.KrullDimension
public import Mathlib.Topology.Sets.Closeds
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Codimension of an irreducible closed subset

## Main definitions

* `codimension`: the supremum of the lengths of strict chains `Y = Y₀ ⊊ Y₁ ⊊ … ⊊ Y_e` of irreducible
  closed subsets, valued in `ℕ∞`.
-/

@[expose] public section

open TopologicalSpace

/-- The codimension of an irreducible closed subset `Y` of `X`: its coheight in the poset of
irreducible closed subsets, that is the supremum of the lengths of strict chains
`Y = Y₀ ⊊ Y₁ ⊊ … ⊊ Y_e`. -/
@[stacks 02I3, ega "0 14.2.1" "codim of irreducible Z", sga "1 II 5.9"]
noncomputable def codimension {X : Type*} [TopologicalSpace X]
    (Y : IrreducibleCloseds X) : ℕ∞ :=
  Order.coheight Y

/-- The codimension of `Y` is its coheight in the poset of irreducible closed subsets. -/
theorem codimension_eq_coheight {X : Type*} [TopologicalSpace X]
    (Y : IrreducibleCloseds X) :
    codimension Y = Order.coheight Y := rfl
