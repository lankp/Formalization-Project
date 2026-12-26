/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Scalars that act bijectively on a module and its subquotients

## Main results

* `Submodule.bijective_smul_submoduleOf`

## Tags

submodule, quotient module, scalar multiplication
-/

public section

namespace Submodule

/-- If `s` acts bijectively on `V` and `N`, `N'` contain every `x` with `s • x` in them, then `s`
acts bijectively on `N'` and on its quotient by `N`. -/
theorem bijective_smul_submoduleOf {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {s : R}
    (hs : Function.Bijective fun x : V ↦ s • x) (N N' : Submodule R V)
    (hN : ∀ x, s • x ∈ N → x ∈ N) (hN' : ∀ x, s • x ∈ N' → x ∈ N') :
    (Function.Bijective fun x : N' ↦ s • x) ∧
      Function.Bijective fun x : N' ⧸ N.submoduleOf N' ↦ s • x := by
  have h (y : N') : ∃ x : N', s • x = y := by
    obtain ⟨x, hx⟩ := hs.2 y.1
    exact ⟨⟨x, hN' x (by rw [show s • x = y from hx]; exact y.2)⟩, Subtype.ext hx⟩
  refine ⟨⟨fun x y hxy ↦ Subtype.ext (hs.1 (congrArg Subtype.val hxy)), h⟩, ?_, fun y ↦ ?_⟩
  · refine (injective_iff_map_eq_zero (LinearMap.lsmul R (N' ⧸ N.submoduleOf N') s)).2 fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 (hN _ ((Submodule.Quotient.mk_eq_zero
      (N.submoduleOf N')).1 hx))
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, rfl⟩ := h y
    exact ⟨Submodule.Quotient.mk x, rfl⟩

end Submodule
