/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.CategoryTheory.PullbackData.LimitSystem
public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Distinguished triangles over the vertex of a directed system

Let `P` be a pullback datum with triangulated pullback functors, over a directed system with a cone.
If the morphisms over the vertex are the filtered colimit of the morphisms over the stages, then a
distinguished triangle over the vertex, two objects of which come from a stage, comes from a stage.

## Main results

* `CategoryTheory.PullbackData.LimitSystem.IsColim.exists_distTriang`.

## References

* [Lan26m] P. Lank, proof of Lemma 2.15.

## Tags

distinguished triangle, directed system
-/

public section

open CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.PullbackData.LimitSystem

/-- Let `F` be a triangulated functor and `E ⟶ Q ⟶ W ⟶ E⟦1⟧` a distinguished triangle whose first
morphism on the right is, up to isomorphisms `q : F.obj Z ≅ Q` and `w : F.obj V ≅ W`, the image of
`d : Z ⟶ V`.  Then `E` is the image of a fibre of `d`. -/
private theorem exists_fibre {C D : Type*} [Category* C] [Category* D] [HasZeroObject C]
    [HasZeroObject D] [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {T : Triangle D} (hT : T ∈ distTriang D) {Z V : C} (q : F.obj Z ≅ T.obj₂)
    (w : F.obj V ≅ T.obj₃) (d : Z ⟶ V) (hd : F.map d ≫ w.hom = q.hom ≫ T.mor₂) :
    ∃ (E : C) (i : E ⟶ Z) (p : V ⟶ E⟦(1 : ℤ)⟧), Triangle.mk i d p ∈ distTriang C ∧
      Nonempty (T.obj₁ ≅ F.obj E) := by
  obtain ⟨E, i, p, h⟩ := distinguished_cocone_triangle₁ d
  have hF := F.map_distinguished _ h
  obtain ⟨e, h₁, h₂⟩ := complete_distinguished_triangle_morphism₁ _ _ hF hT q.hom w.hom hd
  have : IsIso e := isIso₁_of_isIso₂₃ (Triangle.homMk _ _ e q.hom w.hom h₁ hd h₂) hF hT
    q.isIso_hom w.isIso_hom
  exact ⟨E, i, p, h, ⟨(asIso e).symm⟩⟩

private theorem comp_hom_eq_of_conj {C : Type*} [Category* C] {X X' V V' Q W : C} {t : X ≅ X'}
    {d : X' ⟶ V'} {s : V ≅ V'} {q : X ≅ Q} {m : Q ⟶ W} {w : V ≅ W}
    (h : t.hom ≫ d ≫ s.inv = q.hom ≫ m ≫ w.inv) :
    d ≫ (s.symm ≪≫ w).hom = (t.symm ≪≫ q).hom ≫ m := by
  rw [← cancel_epi t.hom, ← cancel_mono w.inv]
  simpa using h

/-- Let `E ⟶ Q ⟶ W ⟶ E⟦1⟧` be a distinguished triangle over the vertex, such that `Q` and `W` are
the pullbacks of objects `X` and `Y` over the stage `i`.  If the morphisms from `X` to `Y` over the
vertex are the filtered colimit of those over the stages above `i`, then `E` is the pullback of the
fibre of a morphism from `X` to `Y` over a stage `j ≥ i`. -/
theorem IsColim.exists_distTriang {A : Type*} [Category* A] {D : A → Type*} [∀ a, Category* (D a)]
    [∀ a, HasZeroObject (D a)] [∀ a, Preadditive (D a)] [∀ a, HasShift (D a) ℤ]
    [∀ a, ∀ n : ℤ, (shiftFunctor (D a) n).Additive] [∀ a, Pretriangulated (D a)]
    {P : PullbackData A D} [∀ {a b : A} (f : a ⟶ b), (P.pull f).CommShift ℤ]
    [∀ {a b : A} (f : a ⟶ b), (P.pull f).IsTriangulated] {b : A} {J : Type*} [Preorder J]
    {S : LimitSystem b J} {i : J} {X Y : D (S.stage i)} (h : (S.above i).IsColim P X Y)
    {T : Triangle (D S.limit)} (hT : T ∈ distTriang _) (x : (P.pull (S.proj i)).obj X ≅ T.obj₂)
    (y : (P.pull (S.proj i)).obj Y ≅ T.obj₃) :
    ∃ (j : J) (hij : i ≤ j) (G : D (S.stage j)) (g : G ⟶ (P.pull (S.transition hij)).obj X)
      (d : (P.pull (S.transition hij)).obj X ⟶ (P.pull (S.transition hij)).obj Y)
      (p : (P.pull (S.transition hij)).obj Y ⟶ G⟦(1 : ℤ)⟧), Triangle.mk g d p ∈ distTriang _ ∧
        Nonempty (T.obj₁ ≅ (P.pull (S.proj j)).obj G) := by
  obtain ⟨j, hij, d, hd⟩ := h.exists_pull_map_eq _ (x.hom ≫ T.mor₂ ≫ y.inv)
  let t := P.triangle (S.proj_transition hij)
  obtain ⟨G, g, p, hG, e⟩ := exists_fibre (P.pull (S.proj j)) hT ((t.app X).symm ≪≫ x)
    ((t.app Y).symm ≪≫ y) d (comp_hom_eq_of_conj (t := t.app X) (s := t.app Y) hd)
  exact ⟨j, hij, G, g, d, p, hG, e⟩

end CategoryTheory.PullbackData.LimitSystem
