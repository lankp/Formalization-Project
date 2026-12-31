/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TriangulatedCategories.Linear.SerreTrace

/-!
# Serre duality at one object

Let `G` be a functor with a Serre trace on a `k`-linear category `C`, and let `Z` be a nonzero
object with `G(Z) ≅ Z[m]` for some `m ≥ 1`.  If `Hom(Z, Z[n]) = 0` for `n ≥ 2`, then `m = 1`, and
`Hom(Z, Z[1])` is the dual of `Hom(Z, Z)`.

## Main results

* `CategoryTheory.IsSerreTrace.finrank_hom_eq`: the dimensions of dual spaces of morphisms.
* `CategoryTheory.IsSerreTrace.finrank_hom_shift_one`: `Hom(Z, Z[1])` has the dimension of
  `Hom(Z, Z)`.
-/

public section

open CategoryTheory Module

namespace CategoryTheory.IsSerreTrace

universe v₁ v₂ u₁ u₂ w

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {A : Type u₂} [Category.{v₂} A] [Preadditive A] [Linear k A] {U : ObjectProperty C}
  {G : U.FullSubcategory ⥤ C} {τ : ∀ P : U.FullSubcategory, Module.Dual k (P.obj ⟶ G.obj P)}

/-- Let `G` have a Serre trace, let `E` be a fully faithful `k`-linear functor to `C`, and let
`E(Z) ≅ P` and `E(W) ≅ G(P)`.  Then `Hom(Q, W)` and `Hom(Z, Q)` have the same dimension. -/
theorem finrank_hom_eq (a : IsSerreTrace G τ) (E : A ⥤ C) [E.Full] [E.Faithful] [E.Additive]
    [E.Linear k] {P : U.FullSubcategory} {Z W : A} (i : E.obj Z ≅ P.obj) (j : E.obj W ≅ G.obj P)
    (Q : A) : finrank k (Q ⟶ W) = finrank k (Z ⟶ Q) := by
  let e (X Y : A) : (X ⟶ Y) ≃ₗ[k] (E.obj X ⟶ E.obj Y) :=
    LinearEquiv.ofBijective (E.mapLinearMap k) ⟨E.map_injective, E.map_surjective⟩
  let d : (E.obj Q ⟶ G.obj P) ≃ₗ[k] Module.Dual k (P.obj ⟶ E.obj Q) :=
    LinearEquiv.ofBijective
      { toFun g := τ P ∘ₗ Linear.rightComp k P.obj g
        map_add' g g' := LinearMap.ext fun s ↦ by simp
        map_smul' c g := LinearMap.ext fun s ↦ by simp } (a.bijective P (E.obj Q))
  rw [((e Q W).trans ((Linear.homCongr k (Iso.refl _) j).trans d)).finrank_eq,
    Subspace.dual_finrank_eq]
  exact ((e Z Q).trans (Linear.homCongr k i (Iso.refl _))).finrank_eq.symm

/-- Let `G` have a Serre trace, let `E` be a fully faithful `k`-linear functor to `C`, and let
`E(Z) ≅ P` and `E(Z[m]) ≅ G(P)` with `m ≥ 1`.  If `Hom(Z, Z[n]) = 0` for `n ≥ 2` and `Z` is not
zero, then `m = 1`, and `Hom(Z, Z[1])` has the dimension of `Hom(Z, Z)`. -/
theorem finrank_hom_shift_one [HasShift A ℤ] (a : IsSerreTrace G τ) (E : A ⥤ C) [E.Full]
    [E.Faithful] [E.Additive] [E.Linear k] {P : U.FullSubcategory} {Z : A} {m : ℤ} (hm : 1 ≤ m)
    (i : E.obj Z ≅ P.obj) (j : E.obj (Z⟦m⟧) ≅ G.obj P)
    (h : ∀ n : ℤ, 2 ≤ n → Subsingleton (Z ⟶ Z⟦n⟧)) [FiniteDimensional k (Z ⟶ Z)]
    [Nontrivial (Z ⟶ Z)] : finrank k (Z ⟶ Z⟦(1 : ℤ)⟧) = finrank k (Z ⟶ Z) := by
  have h₀ := a.finrank_hom_eq E i j Z
  obtain rfl | hm := hm.eq_or_lt
  · exact h₀
  · have := h m hm
    rw [finrank_zero_of_subsingleton] at h₀
    exact absurd h₀ finrank_pos.ne

end CategoryTheory.IsSerreTrace
