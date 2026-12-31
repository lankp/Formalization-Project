/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Order/HeightCoheight.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Order.KrullDimension

/-!
# Height and coheight of a point

## Main results

* `Order.height_add_coheight_le_krullDim`: `height x + coheight x ≤ krullDim α`.
-/

@[expose] public section

namespace Order

/-- In a preorder the height and the coheight of a point add up to at most the Krull dimension. -/
theorem height_add_coheight_le_krullDim {α : Type*} [Preorder α] (x : α) :
    (Order.height x : WithBot ℕ∞) + (Order.coheight x : WithBot ℕ∞) ≤ Order.krullDim α := by
  have : Nonempty α := ⟨x⟩
  rw [← WithBot.coe_add, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun a ↦ Order.height a + Order.coheight a) x)

end Order
