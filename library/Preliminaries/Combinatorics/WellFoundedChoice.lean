/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Order.WellFounded

/-!
# Choice of a family by well-founded recursion

A family of values subject to a condition at each index, which depends only on the values at
smaller indices and can be met whenever it is met at all smaller indices, exists.

## Main results

* `WellFounded.exists_forall_of_forall_exists`: the choice of such a family.

## Tags

well-founded recursion, choice
-/

public section

/-- **Choice by well-founded recursion.**  Let `Q g a x` be a condition on a value `x : X a`
which depends only on the values of the family `g` at the `b` with `r b a`.  If the condition at
`a` can be met as soon as `g` meets it at all `b` with `r b a`, then there is a family meeting it
everywhere. -/
theorem WellFounded.exists_forall_of_forall_exists {α : Type*} {X : α → Type*}
    [∀ a, Nonempty (X a)] {r : α → α → Prop} (hr : WellFounded r)
    (Q : (∀ a, X a) → ∀ a, X a → Prop)
    (hloc : ∀ (g g' : ∀ a, X a) (a : α), (∀ b, r b a → g b = g' b) → ∀ x, Q g a x → Q g' a x)
    (hstep : ∀ (g : ∀ a, X a) (a : α), (∀ b, r b a → Q g b (g b)) → ∃ x, Q g a x) :
    ∃ g : ∀ a, X a, ∀ a, Q g a (g a) := by
  classical
  let ext (a : α) (ih : ∀ b, r b a → X b) (b : α) : X b :=
    if hb : r b a then ih b hb else Classical.arbitrary (X b)
  let next (a : α) (ih : ∀ b, r b a → X b) : X a :=
    if h : ∃ x, Q (ext a ih) a x then h.choose else Classical.arbitrary (X a)
  have hg (a : α) : hr.fix next a = next a fun b _ ↦ hr.fix next b := hr.fix_eq next a
  refine ⟨hr.fix next, fun a ↦ ?_⟩
  induction a using hr.induction with
  | _ a ih =>
    have hagree (b : α) (hb : r b a) : ext a (fun b _ ↦ hr.fix next b) b = hr.fix next b :=
      dite_eq_left hb
    obtain ⟨x, hx⟩ := hstep _ a ih
    have hex : ∃ x, Q (ext a fun b _ ↦ hr.fix next b) a x :=
      ⟨x, hloc _ _ a (fun b hb ↦ (hagree b hb).symm) x hx⟩
    have hval : hr.fix next a = hex.choose := (hg a).trans (dite_eq_left hex)
    exact hval ▸ hloc _ _ a hagree _ hex.choose_spec
