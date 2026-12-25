/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Ring.Basic

/-!
# The module map of a commutative square of rings

## Main definitions

* `ModuleCat.restrictScalarsSquareMap`: for a commutative square of rings $S \to B$,
  $S_1 \to B_1$, the map $B \to B_1$ as a map of $S$-modules.

## Tags

restriction of scalars
-/

open CategoryTheory

universe u

noncomputable section

namespace ModuleCat

variable {S B S₁ B₁ : CommRingCat.{u}}

/-- For a commutative square of rings $S \to B$, $S_1 \to B_1$, the map $B \to B_1$ as a map of
$S$-modules. -/
def restrictScalarsSquareMap (φ : S ⟶ B) (φ₁ : S₁ ⟶ B₁) (a : S ⟶ S₁) (b : B ⟶ B₁)
    (hab : φ ≫ b = a ≫ φ₁) :
    (ModuleCat.restrictScalars.{u, u, u} φ.hom).obj (ModuleCat.of B B) ⟶
    (ModuleCat.restrictScalars.{u, u, u} a.hom).obj
      ((ModuleCat.restrictScalars.{u, u, u} φ₁.hom).obj (ModuleCat.of B₁ B₁)) :=
  ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{u, u, u} φ.hom).obj (ModuleCat.of B B))
    (Y := (ModuleCat.restrictScalars.{u, u, u} a.hom).obj
      ((ModuleCat.restrictScalars.{u, u, u} φ₁.hom).obj (ModuleCat.of B₁ B₁)))
    { toFun := b.hom
      map_add' := map_add b.hom
      map_smul' := fun s x ↦ (map_mul b.hom (φ.hom s) x).trans
        (congrArg (· * b.hom x) (ConcreteCategory.congr_hom hab s)) }

/-- The map `ModuleCat.restrictScalarsSquareMap` is $B \to B_1$ on elements. -/
theorem restrictScalarsSquareMap_apply (φ : S ⟶ B) (φ₁ : S₁ ⟶ B₁) (a : S ⟶ S₁) (b : B ⟶ B₁)
    (hab : φ ≫ b = a ≫ φ₁) (x : B) :
    restrictScalarsSquareMap φ φ₁ a b hab x = b.hom x := rfl

end ModuleCat
