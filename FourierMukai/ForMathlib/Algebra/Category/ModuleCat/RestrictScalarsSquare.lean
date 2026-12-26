/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Basic

/-!
# The module map of a commutative square of rings

## Main definitions

* `ModuleCat.ofSquare`: for a commutative square of rings `f : R → A`, `i : B → S`, the homomorphism
  `A → S` as a morphism of `R`-modules.
* `ModuleCat.restrictScalarsSquareMap`: the same for a commutative square in the category of
  commutative rings.

## Tags

restriction of scalars
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace ModuleCat

section RingHom

variable {R A B S : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing S]
  (f : R →+* A) (g : R →+* B) (h : A →+* S) (i : B →+* S)

/-- For a commutative square of commutative rings, the homomorphism `h : A → S` as a morphism of
`R`-modules. -/
def ofSquare (hw : h.comp f = i.comp g) :
    (restrictScalars.{u, u, u} f).obj (ModuleCat.of A A) ⟶
      (restrictScalars.{u, u, u} g).obj ((restrictScalars.{u, u, u} i).obj (ModuleCat.of S S)) :=
  ModuleCat.ofHom (X := (restrictScalars.{u, u, u} f).obj (ModuleCat.of A A))
    (Y := (restrictScalars.{u, u, u} g).obj ((restrictScalars.{u, u, u} i).obj
      (ModuleCat.of S S)))
    { toFun a := h a
      map_add' := map_add h
      map_smul' r a := (map_mul h (f r) a).trans (congrArg (· * h a) (RingHom.congr_fun hw r)) }

end RingHom

variable {S B S₁ B₁ : CommRingCat.{u}}

/-- For a commutative square of rings $S \to B$, $S_1 \to B_1$, the map $B \to B_1$ as a map of
$S$-modules. -/
def restrictScalarsSquareMap (φ : S ⟶ B) (φ₁ : S₁ ⟶ B₁) (a : S ⟶ S₁) (b : B ⟶ B₁)
    (hab : φ ≫ b = a ≫ φ₁) :
    (ModuleCat.restrictScalars.{u, u, u} φ.hom).obj (ModuleCat.of B B) ⟶
    (ModuleCat.restrictScalars.{u, u, u} a.hom).obj
      ((ModuleCat.restrictScalars.{u, u, u} φ₁.hom).obj (ModuleCat.of B₁ B₁)) :=
  ofSquare φ.hom a.hom b.hom φ₁.hom (congrArg CommRingCat.Hom.hom hab)

/-- The map `ModuleCat.restrictScalarsSquareMap` is $B \to B_1$ on elements. -/
theorem restrictScalarsSquareMap_apply (φ : S ⟶ B) (φ₁ : S₁ ⟶ B₁) (a : S ⟶ S₁) (b : B ⟶ B₁)
    (hab : φ ≫ b = a ≫ φ₁) (x : B) :
    restrictScalarsSquareMap φ φ₁ a b hab x = b.hom x := rfl

end ModuleCat
