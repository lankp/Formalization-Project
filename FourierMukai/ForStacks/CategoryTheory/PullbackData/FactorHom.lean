/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.CategoryTheory.PullbackData.LimitHomSystem

/-!
# The map of morphism sets attached to a factorization

For a factorization `f ≫ g = k`, AxiomMath's `PullbackData.factorHom` sends a morphism
`g^*X ⟶ g^*Y` to a morphism `k^*X ⟶ k^*Y`.  This file computes it on the pullback of a morphism
`X ⟶ Y`, and on the product with an endomorphism of the identity functor.

## Main results

* `CategoryTheory.PullbackData.factorHom_pull_map`: the value on `g^*x` is `k^*x`.
* `CategoryTheory.PullbackData.factorHom_app_comp`: the compatibility with endomorphisms of the
  identity functors.

## Tags

pullback, pseudofunctor
-/

public section

namespace CategoryTheory.PullbackData

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {D : A → Type u₂} [∀ a, Category.{v₂} (D a)]
  (P : PullbackData A D) {a b c : A} {f : a ⟶ b} {g : b ⟶ c} {k : a ⟶ c} (h : f ≫ g = k) {X Y : D c}

/-- The map attached to a factorization sends `g^*x` to `k^*x`. -/
theorem factorHom_pull_map (x : X ⟶ Y) : P.factorHom h ((P.pull g).map x) = (P.pull k).map x := by
  have nat := (P.triangle h).hom.naturality x
  simp only [Functor.comp_map] at nat
  simp only [factorHom, Functor.conjHom]
  rw [← reassoc_of% nat, Iso.hom_inv_id_app, Category.comp_id]

/-- If `f^*` carries the endomorphism `m` of the identity functor to `n` on `g^*X`, then the map
attached to a factorization sends the composite of `m` with `φ` to the composite of `n` with the
image of `φ`. -/
theorem factorHom_app_comp {m : 𝟭 (D b) ⟶ 𝟭 (D b)} {n : 𝟭 (D a) ⟶ 𝟭 (D a)}
    (hm : (P.pull f).map (m.app ((P.pull g).obj X)) = n.app ((P.pull f).obj ((P.pull g).obj X)))
    (φ : (P.pull g).obj X ⟶ (P.pull g).obj Y) :
    P.factorHom h (m.app ((P.pull g).obj X) ≫ φ) = n.app ((P.pull k).obj X) ≫ P.factorHom h φ := by
  have nat := n.naturality ((P.triangle h).hom.app X)
  let r := (P.pull f).map φ ≫ (P.triangle h).inv.app Y
  simp only [factorHom, Functor.conjHom, Functor.map_comp, Category.assoc]
  exact (congrArg (fun a ↦ (P.triangle h).hom.app X ≫ a ≫ r) hm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) nat).trans (Category.assoc _ _ _)))

end CategoryTheory.PullbackData
