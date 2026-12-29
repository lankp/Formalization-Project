/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Zero morphisms and isomorphisms of arrows

A morphism that is isomorphic to a zero morphism, in the category of arrows, is zero.

## Main results

* `CategoryTheory.Arrow.eq_zero_of_iso`

## Tags

arrow category, zero morphism
-/

public section

namespace CategoryTheory.Arrow

open Limits

/-- A morphism isomorphic to a zero morphism is zero. -/
theorem eq_zero_of_iso {C : Type*} [Category* C] [HasZeroMorphisms C] {a b c d : C}
    {f : a ⟶ b} {g : c ⟶ d} (e : Arrow.mk f ≅ Arrow.mk g) (hf : f = 0) : g = 0 := by
  have h : e.inv.left ≫ f = g ≫ e.inv.right := e.inv.w
  exact (cancel_mono e.inv.right).1 (h.symm.trans
    ((congrArg (e.inv.left ≫ ·) hf).trans (comp_zero.trans zero_comp.symm)))

end CategoryTheory.Arrow
