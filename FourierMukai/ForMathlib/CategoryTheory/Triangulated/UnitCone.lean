/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Morphisms from the cone of a unit

Let `F ⊣ G` be adjoint functors of triangulated categories with `G` exact, `E` an object and `Q` the
cone of the unit `E ⟶ G(F(E))`.  Every morphism from `E` to `G(Y)` factors through the unit.  If
every morphism `G(F(E)) ⟶ G(Y)` is the image of a morphism `F(E) ⟶ Y`, then the factorization is
unique, and there is no nonzero morphism from `Q` to `G(Y)`.

## Main results

* `CategoryTheory.Adjunction.exists_map_eq_of_isIso_map`: a fraction `G(g) ∘ G(s)⁻¹` with
  `s : Z ⟶ F(E)` is the image of a morphism.
* `CategoryTheory.Adjunction.eq_zero_of_distinguished_unit`: the vanishing.

## References

* [Lan26m] P. Lank, the proof of Lemma 6.8.

## Tags

adjunction, unit, triangulated category
-/

public section

open CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasShift D ℤ] [Preadditive D]

/-- Let `E ⟶ P ⟶ Q ⟶ E[1]` be a distinguished triangle.  If a morphism `P ⟶ Y` is zero as soon as
its composite with `E ⟶ P` is, and every morphism `E ⟶ Y[-1]` factors through `E ⟶ P`, then every
morphism `Q ⟶ Y` is zero. -/
private theorem eq_zero_of_distinguished {E P Q : C} {a : E ⟶ P} {b : P ⟶ Q} {c : Q ⟶ E⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a b c ∈ distTriang C) {Y : C} (h₁ : ∀ v : P ⟶ Y, a ≫ v = 0 → v = 0)
    (h₂ : ∀ w : E ⟶ Y⟦(-1 : ℤ)⟧, ∃ t, a ≫ t = w) (u : Q ⟶ Y) : u = 0 := by
  have hab : a ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hca : c ≫ a⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  obtain ⟨u', hu⟩ := Triangle.yoneda_exact₃ _ hT u (h₁ _ (by
    rw [← Category.assoc]; exact (congrArg (· ≫ u) hab).trans zero_comp))
  let e : (Y⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ Y := shiftNegShift Y 1
  obtain ⟨w, hw⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (u' ≫ e.inv)
  obtain ⟨t, rfl⟩ := h₂ w
  rw [← cancel_mono e.inv, zero_comp, hu]
  refine (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) hw.symm).trans ?_)
  rw [Functor.map_comp, ← Category.assoc, hca, zero_comp]

namespace Adjunction

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.CommShift ℤ]

include adj

/-- Let `F ⊣ G` with `G` exact, `s : Z ⟶ F(E)` a morphism such that `G(s)` is an isomorphism, and
`g : Z ⟶ Y`.  Then `G(g) ∘ G(s)⁻¹` is the image under `G` of a morphism `F(E) ⟶ Y`: there is no
nonzero morphism from `F(E)` to the cone of `s`, which is killed by `G`, so that `s` has a
section. -/
theorem exists_map_eq_of_isIso_map [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] [G.IsTriangulated] {E : C} {Y Z : D} (s : Z ⟶ F.obj E) (g : Z ⟶ Y)
    (hs : IsIso (G.map s)) {v : G.obj (F.obj E) ⟶ G.obj Y} (hv : G.map s ≫ v = G.map g) :
    ∃ g' : F.obj E ⟶ Y, G.map g' = v := by
  obtain ⟨X, p, d, hT⟩ := distinguished_cocone_triangle s
  have hX : IsZero (G.obj X) := (Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished _ hT)).2 hs
  have hp : p = 0 := (adj.homEquiv E X).injective (hX.eq_of_tgt _ _)
  obtain ⟨s', hs'⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 _) ((Category.id_comp _).trans hp)
  refine ⟨s' ≫ g, ?_⟩
  rw [Functor.map_comp, ← hv, ← Category.assoc, ← Functor.map_comp]
  exact (congrArg (fun x ↦ G.map x ≫ v) hs'.symm).trans (by simp)

/-- Let `F ⊣ G` be an adjunction, `G` additive and compatible with shifts, and let `Q` be the cone
of the unit `E ⟶ G(F(E))`.  If every morphism `G(F(E)) ⟶ G(Y)` is the image of a morphism
`F(E) ⟶ Y`, then every morphism `Q ⟶ G(Y)` is zero. -/
theorem eq_zero_of_distinguished_unit [G.Additive] {E Q : C}
    {b : G.obj (F.obj E) ⟶ Q} {c : Q ⟶ E⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (adj.unit.app E) b c ∈ distTriang C) {Y : D}
    (h : ∀ v : G.obj (F.obj E) ⟶ G.obj Y, ∃ g : F.obj E ⟶ Y, G.map g = v) (u : Q ⟶ G.obj Y) :
    u = 0 := by
  refine eq_zero_of_distinguished hT (fun v hv ↦ ?_) (fun w ↦ ?_) u
  · obtain ⟨g, rfl⟩ := h v
    have h₀ : adj.homEquiv E Y 0 = 0 := by rw [adj.homEquiv_unit, Functor.map_zero, comp_zero]
    rw [(adj.homEquiv E Y).injective (((adj.homEquiv_unit _ _ _).trans hv).trans h₀.symm),
      Functor.map_zero]
  · let i := (G.commShiftIso (-1 : ℤ)).app Y
    refine ⟨G.map ((adj.homEquiv E _).symm (w ≫ i.inv)) ≫ i.hom, ?_⟩
    have h₀ := (adj.homEquiv_unit _ _ _).symm.trans
      ((adj.homEquiv E _).apply_symm_apply (w ≫ i.inv))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i.hom) h₀).trans ?_)
    simp

end Adjunction

end CategoryTheory
