/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Subobject/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Images and preimages of subobjects
-/

@[expose] public section

namespace CategoryTheory.Subobject

open Limits

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- The image of a subobject `X'` lies in `Y'` if and only if `X'` lies in the preimage of `Y'`. -/
lemma exists_le_iff_le_pullback [HasImages C] [HasPullbacks C] {X Y : C} (f : X ⟶ Y)
    (X' : Subobject X) (Y' : Subobject Y) :
    («exists» f).obj X' ≤ Y' ↔ X' ≤ (pullback f).obj Y' :=
  (existsPullbackAdj f).gc.le_iff_le

end CategoryTheory.Subobject
