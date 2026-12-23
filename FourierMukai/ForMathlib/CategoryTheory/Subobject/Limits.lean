/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Subobject.Limits

/-!
# The quotient of the top subobject by the bottom one

For subobjects $X \le Y$ of an object $A$ of an abelian category with $X = \bot$ and $Y = \top$,
the quotient $Y / X$ is $A$.

## Main definitions

* `CategoryTheory.Subobject.cokernelOfLEIsoOfEqBotOfEqTop`: the isomorphism $Y / X \cong A$.

## Main results

* `CategoryTheory.Subobject.ofLE_eq_zero_of_eq_bot`: the inclusion of the bottom subobject into
  any subobject is zero.

## Tags

subobject, cokernel, filtration
-/

universe v u

open CategoryTheory.Limits

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [Abelian C] {A : C} {X Y : Subobject A}

/-- The inclusion of the bottom subobject into any subobject is zero. -/
theorem ofLE_eq_zero_of_eq_bot (h : X ≤ Y) (hX : X = ⊥) : X.ofLE Y h = 0 := by
  subst hX
  rw [← cancel_mono Y.arrow, ofLE_arrow, zero_comp, bot_arrow]

/-- For subobjects $X \le Y$ of $A$ with $X = \bot$ and $Y = \top$, the quotient $Y / X$ is
isomorphic to $A$. -/
noncomputable def cokernelOfLEIsoOfEqBotOfEqTop (h : X ≤ Y) (hX : X = ⊥) (hY : Y = ⊤) :
    cokernel (X.ofLE Y h) ≅ A :=
  have : IsIso Y.arrow := (isIso_arrow_iff_eq_top Y).2 hY
  cokernelIsoOfEq (ofLE_eq_zero_of_eq_bot h hX) ≪≫ cokernelZeroIsoTarget ≪≫ asIso Y.arrow

end CategoryTheory.Subobject
