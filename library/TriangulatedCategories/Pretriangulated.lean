/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Distinguished triangles in a pretriangulated category

General statements on distinguished triangles of a pretriangulated category `C`: comparison of the
first or third objects, the triangle of an isomorphism `X ⊞ Z ≅ Z`, shifts, and triangles of a
triangulated subcategory.

## Main results

* `CategoryTheory.Pretriangulated.exists_iso_obj₁_of_iso`: isomorphisms of the second and third
  objects, compatible with the second morphisms, extend to the first objects.
* `CategoryTheory.Pretriangulated.exists_iso_obj₃_of_section`: the cone of a split epimorphism is
  the shift of its kernel.
* `CategoryTheory.Pretriangulated.exists_distTriang_of_shift`: from a triangle on `F⟦n⟧` to one on
  `F`.
* `CategoryTheory.Pretriangulated.distinguished_of_biprod_iso`: an isomorphism `X ⊞ Z ≅ Z` gives a
  distinguished triangle `X ⟶ Z ⟶ Z ⟶ X⟦1⟧` with zero connecting morphism.
* `CategoryTheory.Pretriangulated.comp_mor₃_eq_zero_of_forall_comp_mor₁`: if composition with
  `T.mor₁` is injective on `Hom(H, T.obj₁)`, then `T.mor₃` is zero on morphisms from `H⟦1⟧`.
* `CategoryTheory.ObjectProperty.exists_distTriang_homMk`: a distinguished triangle of `C` with
  vertices in a triangulated subcategory `P` gives one of `P` with the same first two morphisms.
-/

public section

universe v u

open CategoryTheory.Limits

namespace CategoryTheory

open Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Pretriangulated

/-- An isomorphism between the second and third objects of two distinguished triangles, compatible
with the second morphisms, extends to the first objects. -/
theorem exists_iso_obj₁_of_iso {T T' : Triangle C} (hT : T ∈ distTriang C) (hT' : T' ∈ distTriang C)
    (e₂ : T.obj₂ ≅ T'.obj₂) (e₃ : T.obj₃ ≅ T'.obj₃) (comm : T.mor₂ ≫ e₃.hom = e₂.hom ≫ T'.mor₂) :
    ∃ e₁ : T.obj₁ ≅ T'.obj₁, T.mor₁ ≫ e₂.hom = e₁.hom ≫ T'.mor₁ := by
  obtain ⟨a, ha₁, ha₃⟩ := complete_distinguished_triangle_morphism₁ T T' hT hT' e₂.hom e₃.hom comm
  let φ : T ⟶ T' := Triangle.homMk _ _ a e₂.hom e₃.hom ha₁ comm ha₃
  have : IsIso a := isIso₁_of_isIso₂₃ φ hT hT' (inferInstanceAs (IsIso e₂.hom))
    (inferInstanceAs (IsIso e₃.hom))
  exact ⟨asIso a, ha₁⟩

/-- **Cone of a split epimorphism.**  Let `S` be a distinguished triangle whose first morphism has a
section `s`, and let `κ : K ⟶ S.obj₁` have a retraction `r` with `r ≫ κ = 𝟙 - S.mor₁ ≫ s`.  Then
`S.obj₃` is `K⟦1⟧`, the connecting morphism being `κ⟦1⟧`. -/
theorem exists_iso_obj₃_of_section {S : Triangle C} (hS : S ∈ distTriang C) {K : C}
    {s : S.obj₂ ⟶ S.obj₁} {κ : K ⟶ S.obj₁} {r : S.obj₁ ⟶ K} (hs : s ≫ S.mor₁ = 𝟙 _)
    (hκr : κ ≫ r = 𝟙 _) (hrκ : r ≫ κ = 𝟙 _ - S.mor₁ ≫ s) :
    ∃ w : K⟦(1 : ℤ)⟧ ≅ S.obj₃, w.hom ≫ S.mor₃ = κ⟦(1 : ℤ)⟧' := by
  have hκ : κ ≫ S.mor₁ = 0 := by
    have h := κ ≫= hrκ
    rw [reassoc_of% hκr, Preadditive.comp_sub, Category.comp_id, eq_comm, sub_eq_self] at h
    simpa [hs] using h =≫ S.mor₁
  have h₂ : S.mor₂ = 0 := by
    rw [← Category.id_comp S.mor₂, ← hs, Category.assoc, comp_distTriang_mor_zero₁₂ _ hS,
      comp_zero]
  have hδ : ∀ {Z : C} (x : Z ⟶ S.obj₃), x ≫ S.mor₃ = 0 → x = 0 := by
    intro Z x hx
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hS x hx
    rw [hg, h₂, comp_zero]
  have h31 : S.mor₃ ≫ S.mor₁⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hS
  obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₁ _ hS (κ⟦(1 : ℤ)⟧')
    (by rw [← Functor.map_comp, hκ, Functor.map_zero])
  refine ⟨⟨w, S.mor₃ ≫ r⟦(1 : ℤ)⟧', ?_, ?_⟩, hw.symm⟩
  · rw [← Category.assoc, ← hw, ← Functor.map_comp, hκr, CategoryTheory.Functor.map_id]
  · rw [← sub_eq_zero]
    refine hδ _ ?_
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, Category.assoc, ← hw,
      ← Functor.map_comp, hrκ, Functor.map_sub, CategoryTheory.Functor.map_id, Functor.map_comp,
      Preadditive.comp_sub, reassoc_of% h31]
    simp

/-- A distinguished triangle `E ⟶ F⟦n⟧ ⟶ D ⟶ E⟦1⟧`, shifted by `n'` with `n + n' = 0`, is a
distinguished triangle `E⟦n'⟧ ⟶ F ⟶ D⟦n'⟧ ⟶ E⟦n'⟧⟦1⟧` on `F` itself. -/
theorem exists_distTriang_of_shift {E F D : C} {n n' : ℤ} (h : n + n' = 0)
    {a : E ⟶ F⟦n⟧} {f : F⟦n⟧ ⟶ D} {b : D ⟶ E⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a f b ∈ distTriang C) :
    ∃ (a' : E⟦n'⟧ ⟶ F) (f' : F ⟶ D⟦n'⟧) (b' : D⟦n'⟧ ⟶ E⟦n'⟧⟦(1 : ℤ)⟧),
      Triangle.mk a' f' b' ∈ distTriang C := by
  have key (T : Triangle C) (hT : T ∈ distTriang C) (e : T.obj₂ ≅ F) :
      Triangle.mk (T.mor₁ ≫ e.hom) (e.inv ≫ T.mor₂) T.mor₃ ∈ distTriang C :=
    isomorphic_distinguished T hT _
      (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) (by simp) (by simp) (by simp))
  exact ⟨_, _, _, key _ (Triangle.shift_distinguished _ hT n')
    ((shiftFunctorCompIsoId C n n' h).app F)⟩

/-- An isomorphism `e : X ⊞ Z ≅ Z` gives a distinguished triangle `X ⟶ Z ⟶ Z ⟶ X⟦1⟧` with zero
connecting morphism. -/
theorem distinguished_of_biprod_iso {X Z : C} (e : X ⊞ Z ≅ Z) :
    Triangle.mk (biprod.inl ≫ e.hom) (e.inv ≫ biprod.snd) (0 : Z ⟶ X⟦(1 : ℤ)⟧) ∈ distTriang C :=
  isomorphic_distinguished _ (binaryBiproductTriangle_distinguished X Z) _
    (Triangle.isoMk _ _ (Iso.refl X) e.symm (Iso.refl Z)
      (by dsimp [binaryBiproductTriangle]; simp) (by dsimp [binaryBiproductTriangle]; simp)
      (by dsimp [binaryBiproductTriangle]; simp))

/-- Let `T` be a distinguished triangle and `H` an object such that a morphism `H ⟶ T.obj₁` is zero
as soon as its composite with `T.mor₁` is.  Then every morphism from `H⟦1⟧` to `T.obj₃` has
composite zero with the connecting morphism `T.mor₃`. -/
theorem comp_mor₃_eq_zero_of_forall_comp_mor₁ {T : Triangle C} (hT : T ∈ distTriang C) {H K : C}
    (e : H⟦(1 : ℤ)⟧ ≅ K) (h : ∀ w : H ⟶ T.obj₁, w ≫ T.mor₁ = 0 → w = 0) (y : K ⟶ T.obj₃) :
    y ≫ T.mor₃ = 0 := by
  obtain ⟨w, hw⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (e.hom ≫ y ≫ T.mor₃)
  have hw0 : w ≫ T.mor₁ = 0 := by
    apply (shiftFunctor C (1 : ℤ)).map_injective
    rw [Functor.map_comp, hw, Functor.map_zero, Category.assoc, Category.assoc,
      comp_distTriang_mor_zero₃₁ _ hT, comp_zero, comp_zero]
  rw [h w hw0, Functor.map_zero] at hw
  rw [← cancel_epi e.hom, comp_zero, ← hw]

end Pretriangulated

/-- The first two morphisms of a distinguished triangle of `C` whose vertices lie in a triangulated
subcategory `P` are the first two morphisms of a distinguished triangle of `P`. -/
theorem ObjectProperty.exists_distTriang_homMk (P : ObjectProperty C) [P.IsTriangulated]
    {T : Triangle C} (hT : T ∈ distTriang C) (h₁ : P T.obj₁) (h₂ : P T.obj₂) (h₃ : P T.obj₃) :
    ∃ δ : (⟨T.obj₃, h₃⟩ : P.FullSubcategory) ⟶ (⟨T.obj₁, h₁⟩ : P.FullSubcategory)⟦(1 : ℤ)⟧,
      Triangle.mk (P.homMk T.mor₁ : (⟨T.obj₁, h₁⟩ : P.FullSubcategory) ⟶ ⟨T.obj₂, h₂⟩)
        (P.homMk T.mor₂) δ ∈ distTriang P.FullSubcategory := by
  let X₁ : P.FullSubcategory := ⟨T.obj₁, h₁⟩
  let X₃ : P.FullSubcategory := ⟨T.obj₃, h₃⟩
  let δ : P.ι.obj X₃ ⟶ P.ι.obj (X₁⟦(1 : ℤ)⟧) := T.mor₃ ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app X₁
  refine ⟨P.fullyFaithfulι.preimage δ, ?_⟩
  rw [← P.ι.map_distinguished_iff]
  refine isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (.refl _) (.refl _) (.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have h : P.ι.map (P.fullyFaithfulι.preimage δ) ≫
        (P.ι.commShiftIso (1 : ℤ)).hom.app X₁ = T.mor₃ := by
      rw [P.fullyFaithfulι.map_preimage, Category.assoc, Iso.inv_hom_id_app]
      exact Category.comp_id _
    exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.comp_id _).trans (h.trans (Category.id_comp _).symm))

end CategoryTheory
