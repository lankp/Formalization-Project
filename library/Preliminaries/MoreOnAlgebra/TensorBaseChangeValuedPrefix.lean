/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorBaseChangeValuedPrefix.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Equal factors of a composition

Two factors of a composition may be replaced by equal ones. The factor is given as a value `p z`, so
that an equation `z = z'` applies to it.

## Main results

* `Dualizing.comp_congr_head`: the statement for the first factor.
* `Dualizing.comp_congr_slot`: the statement for the third factor.
-/

@[expose] public section

open CategoryTheory

namespace Dualizing

/-- If `z = z'`, the first factor `p z` of a composition may be replaced by `p z'`. -/
theorem comp_congr_head {C : Type*} [Category* C] {W X Z : C}
    {α : Sort*} {z z' : α} (hz : z = z') (p : α → (W ⟶ X)) {r : X ⟶ Z} {g : W ⟶ Z}
    (h : p z ≫ r = g) : p z' ≫ r = g := by
  subst hz
  exact h

/-- If `z = z'`, the third factor `p z` of a composition may be replaced by `p z'`. -/
theorem comp_congr_slot {C : Type*} [Category* C] {W X₁ X₂ X₃ Z : C}
    {α : Sort*} {z z' : α} (hz : z = z') (a : W ⟶ X₁) (b : X₁ ⟶ X₂) (p : α → (X₂ ⟶ X₃))
    {r : X₃ ⟶ Z} {g : W ⟶ Z} (h : a ≫ b ≫ p z ≫ r = g) : a ≫ b ≫ p z' ≫ r = g := by
  subst hz
  exact h

end Dualizing

end
