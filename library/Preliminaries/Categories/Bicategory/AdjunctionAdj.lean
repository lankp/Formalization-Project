/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj

/-!
# The components of an `eqToHom` in the bicategory of adjunctions

In Mathlib's bicategory `CategoryTheory.Bicategory.Adj B` of adjunctions in a bicategory `B`, a
2-morphism is a pair of conjugate 2-morphisms between the left and the right adjoints.  The two
components of the 2-morphism `eqToHom h` of an equality `h` of adjunctions are the `eqToHom` of
the induced equalities of the left and of the right adjoints.

## Main results

* `CategoryTheory.Bicategory.Adj.eqToHom_τl`, `CategoryTheory.Bicategory.Adj.eqToHom_τr`.
-/

public section

namespace CategoryTheory.Bicategory.Adj

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : Adj B}

/-- The component on the left adjoints of the 2-morphism `eqToHom h` of `Adj B` is the `eqToHom`
of the equality of the left adjoints. -/
@[simp]
lemma eqToHom_τl {α β : a ⟶ b} (h : α = β) :
    (eqToHom h).τl = eqToHom (congrArg (fun γ : a ⟶ b ↦ γ.l) h) := by
  subst h
  simp

/-- The component on the right adjoints of the 2-morphism `eqToHom h` of `Adj B` is the `eqToHom`
of the equality of the right adjoints, in the opposite direction. -/
@[simp]
lemma eqToHom_τr {α β : a ⟶ b} (h : α = β) :
    (eqToHom h).τr = eqToHom (congrArg (fun γ : a ⟶ b ↦ γ.r) h.symm) := by
  subst h
  simp

end CategoryTheory.Bicategory.Adj
