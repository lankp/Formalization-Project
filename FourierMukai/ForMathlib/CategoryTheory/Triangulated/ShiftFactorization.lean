/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

/-!
# Shifts of a triangle with a factorization

A distinguished triangle `M ⟶ A ⟶ N ⟶ M[1]`, a functor `L` that commutes with shifts and a
factorization of the image of `M ⟶ A` under `L` can be shifted together.

## Main results

* `CategoryTheory.Pretriangulated.exists_shift_triangle_and_factorization`: the shifted triangle and
  the shifted factorization.
* `CategoryTheory.Triangulated.TStructure.shift_map_comp_eq_zero`: vanishing of composites with
  morphisms to `D^{≥ 0}`, after a shift.
-/

public section

open CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory

/-- Let `M ⟶ A ⟶ N ⟶ M[1]` be a distinguished triangle, let `L` be a functor that commutes with
shifts, and let `L(c)` factor as `t : L M ⟶ G` followed by `cZ : G ⟶ L A`.  Then the shift by `n` of
the triangle has the same shape, and its first morphism factors on the side of `L` through the shift
of `t`. -/
theorem Pretriangulated.exists_shift_triangle_and_factorization
    {C D : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* D] [HasShift D ℤ]
    (L : C ⥤ D) [L.CommShift ℤ] {M A N A₁ N₁ : C} {c : M ⟶ A} {a : A ⟶ N} {b : N ⟶ M⟦(1 : ℤ)⟧}
    (hT : Triangle.mk c a b ∈ distTriang C) {G : D} {t : L.obj M ⟶ G} {cZ : G ⟶ L.obj A}
    (hc : t ≫ cZ = L.map c) (n : ℤ) (eA : A⟦n⟧ ≅ A₁) (eN : N⟦n⟧ ≅ N₁) :
    ∃ (c₁ : M⟦n⟧ ⟶ A₁) (a₁ : A₁ ⟶ N₁) (b₁ : N₁ ⟶ M⟦n⟧⟦(1 : ℤ)⟧) (cZ₁ : G⟦n⟧ ⟶ L.obj A₁),
      Triangle.mk c₁ a₁ b₁ ∈ distTriang C ∧
        ((L.commShiftIso n).hom.app M ≫ t⟦n⟧') ≫ cZ₁ = L.map c₁ ∧
        cZ₁ ≫ L.map a₁ = (cZ ≫ L.map a)⟦n⟧' ≫ (L.commShiftIso n).inv.app N ≫ L.map eN.hom := by
  obtain ⟨b', hb'⟩ : ∃ b', Triangle.mk (c⟦n⟧') (a⟦n⟧') b' ∈ distTriang C := by
    have h := Triangle.shift_distinguished _ hT n
    refine ⟨n.negOnePow • (b⟦n⟧' ≫ (shiftFunctorComm C 1 n).hom.app M), ?_⟩
    refine isomorphic_distinguished _ h _ (Triangle.isoMk _ _ (Iso.refl _)
      (n.negOnePow • Iso.refl _) (Iso.refl _) ?_ ?_ ?_) <;>
      simp [Triangle.shiftFunctor, smul_smul]
  refine ⟨c⟦n⟧' ≫ eA.hom, eA.inv ≫ a⟦n⟧' ≫ eN.hom, eN.inv ≫ b',
    cZ⟦n⟧' ≫ (L.commShiftIso n).inv.app A ≫ L.map eA.hom, ?_, ?_, ?_⟩
  · exact isomorphic_distinguished _ hb' _ (Triangle.isoMk _ _ (Iso.refl _) eA.symm eN.symm
      (by simp) (by simp) (by simp))
  · have h₁ := (L.commShiftIso n).inv.naturality c
    dsimp only [Functor.comp_map, Functor.comp_obj] at h₁
    rw [Category.assoc, ← Functor.map_comp_assoc, hc, reassoc_of% h₁, L.map_comp]
    exact (Iso.hom_inv_id_app_assoc _ _ _)
  · have h₁ := (L.commShiftIso n).inv.naturality a
    dsimp only [Functor.comp_map, Functor.comp_obj] at h₁
    rw [Category.assoc, Category.assoc, ← L.map_comp, eA.hom_inv_id_assoc, L.map_comp,
      ← reassoc_of% h₁, Functor.map_comp, Category.assoc]

/-- If `u : G ⟶ N` composed with every morphism from `N` to an object of `D^{≥ 0}` is zero, then its
shift `u[n]` composed with every morphism from `N[n]` to an object of `D^{≥ -n}` is zero. -/
theorem Triangulated.TStructure.shift_map_comp_eq_zero {D : Type*} [Category* D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] (t : Triangulated.TStructure D) {G N : D} {u : G ⟶ N}
    (h : ∀ E : D, t.IsGE E 0 → ∀ f : N ⟶ E, u ≫ f = 0) (n : ℤ) {E : D} (hE : t.IsGE E (-n))
    (f : N⟦n⟧ ⟶ E) : u⟦n⟧' ≫ f = 0 := by
  refine (shiftFunctor D (-n)).map_injective ?_
  have h₁ := h (E⟦-n⟧) (t.isGE_shift E (-n) (-n) 0 (by lia))
    ((shiftShiftNeg N n).inv ≫ f⟦-n⟧')
  rw [← cancel_epi (shiftShiftNeg G n).inv, Functor.map_comp, Functor.map_zero, comp_zero, ← h₁]
  exact ((reassoc_of% ((shiftFunctorCompIsoId D n (-n) (by lia)).inv.naturality u)) _).symm

end CategoryTheory
