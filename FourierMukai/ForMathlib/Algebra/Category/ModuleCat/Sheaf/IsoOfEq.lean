/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf

/-!
# Isomorphisms of equal sheaves of modules

Two equal sheaves of modules whose sheaves of sections are the same by definition are isomorphic by
the identity on sections.

## Main definitions

* `SheafOfModules.isoOfEq`: this isomorphism.

## Main results

* `SheafOfModules.homOfEq_eq`: it is the transport along the equality.
-/

@[expose] public noncomputable section

open CategoryTheory

universe w w' w''

namespace SheafOfModules

variable {C : Type w''} [Category.{w'} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- For `M = N`, a morphism of the underlying sheaves of groups which is the identity on sections
is a morphism of modules. -/
@[simps]
def homOfEq {M N : SheafOfModules.{w} R} (h : M = N)
    (e : M.val.presheaf ⟶ N.val.presheaf)
    (he : ∀ (V : Cᵒᵖ) (z : M.val.obj V), HEq (e.app V z) z) : M ⟶ N where
  val := PresheafOfModules.homMk e fun V r z ↦ by
    subst h
    exact (eq_of_heq (he V (r • z))).trans (congrArg (r • ·) (eq_of_heq (he V z)).symm)

/-- The morphism of modules given by the identity on sections is the transport along the
equality. -/
theorem homOfEq_eq {M N : SheafOfModules.{w} R} (h : M = N)
    (e : M.val.presheaf ⟶ N.val.presheaf)
    (he : ∀ (V : Cᵒᵖ) (z : M.val.obj V), HEq (e.app V z) z) :
    homOfEq h e he = eqToHom h := by
  subst h
  exact SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V ↦
    ModuleCat.hom_ext <| LinearMap.ext fun z ↦ eq_of_heq (he V z)

/-- For `M = N`, a morphism of the underlying sheaves of groups which is the identity on sections
is an isomorphism of modules. -/
@[simps! hom]
def isoOfEq {M N : SheafOfModules.{w} R} (h : M = N)
    (e : M.val.presheaf ⟶ N.val.presheaf)
    (he : ∀ (V : Cᵒᵖ) (z : M.val.obj V), HEq (e.app V z) z) : M ≅ N :=
  have : IsIso (homOfEq h e he) := by
    rw [homOfEq_eq]
    infer_instance
  asIso (homOfEq h e he)

/-- A composite of two morphisms of modules is a composite of three as soon as they agree on
sections. -/
theorem comp_eq_comp_comp_of_val_app {M N M' P Q : SheafOfModules.{w} R} (p : M ⟶ N) (j : N ⟶ Q)
    (i : M ⟶ M') (m : M' ⟶ P) (c : P ⟶ Q)
    (h : ∀ (V : Cᵒᵖ) (z : M.val.obj V),
      j.val.app V (p.val.app V z) = c.val.app V (m.val.app V (i.val.app V z))) :
    p ≫ j = i ≫ m ≫ c :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V ↦
    ModuleCat.hom_ext <| LinearMap.ext fun z ↦ h V z

end SheafOfModules
