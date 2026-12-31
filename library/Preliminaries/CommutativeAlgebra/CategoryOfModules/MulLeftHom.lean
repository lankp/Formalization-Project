/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Multiplication by an element as a morphism of modules

## Main definitions

* `ModuleCat.mulLeftHom`: multiplication by an element of an `A`-algebra `R` as an endomorphism of
  the `A`-module `R`.
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace ModuleCat

variable (A : Type u) {R : Type u} [CommRing A] [CommRing R] [Algebra A R]

/-- Multiplication by an element `r` of an `A`-algebra `R`, as an endomorphism of the `A`-module
`R`. -/
def mulLeftHom (r : R) : ModuleCat.of A R ⟶ ModuleCat.of A R :=
  ModuleCat.ofHom (LinearMap.mulLeft A r)

/-- The endomorphism `mulLeftHom A r` of `R` is Mathlib's `LinearMap.mulLeft`. -/
lemma mulLeftHom_eq (r : R) : mulLeftHom A r = ModuleCat.ofHom (LinearMap.mulLeft A r) :=
  rfl

/-- The endomorphism `mulLeftHom A r` of the `A`-module `R` sends `x` to `r * x`. -/
@[simp]
lemma mulLeftHom_apply (r x : R) : mulLeftHom A r x = r * x :=
  rfl

end ModuleCat
