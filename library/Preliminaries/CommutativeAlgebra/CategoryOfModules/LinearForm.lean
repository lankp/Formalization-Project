/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Nonzero linear forms

A nonzero module over a field has a nonzero linear form.  This is stated for a commutative ring that
is a field (`IsField`), in the category of modules.

## Main results

* `ModuleCat.exists_hom_ne_zero_of_isField`: the nonzero linear form.

## Tags

vector space, linear form, dual
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

/-- A nonzero module over a field has a nonzero linear form. -/
theorem ModuleCat.exists_hom_ne_zero_of_isField {R : Type u} [CommRing R] (hR : IsField R)
    {V : ModuleCat.{u} R} (hV : ¬IsZero V) : ∃ l : V ⟶ ModuleCat.of R R, l ≠ 0 := by
  let _ := hR.toField
  by_contra h
  push Not at h
  suffices Subsingleton V from hV (ModuleCat.isZero_of_subsingleton V)
  refine ⟨fun a b ↦ sub_eq_zero.1 ?_⟩
  exact (Module.forall_dual_apply_eq_zero_iff R (a - b)).1 fun l ↦
    congrArg (fun f : V ⟶ ModuleCat.of R R ↦ f.hom (a - b)) (h (ModuleCat.ofHom l))
