/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# The action of functors on shifted morphisms

Let `f : X ⟶ Y⟦a⟧` be a shifted morphism and `F` a functor that commutes with the shifts.  This
file describes the shifted morphism `f.map F : F(X) ⟶ F(Y)⟦a⟧` after composition with morphisms on
both sides, and along a natural transformation, in terms of the composition of the category.

## Main results

* `CategoryTheory.ShiftedHom.map_comp_shift_map`: the image of `u ≫ f ≫ v⟦a⟧'`.
* `CategoryTheory.ShiftedHom.map_comp_shift_app`: naturality for a transformation `F ⟶ G` that
  commutes with the shifts.
* `CategoryTheory.ShiftedHom.map_conj_of_iso`: the conjugate of `f` by an isomorphism, mapped by a
  functor `Φ`, when `T' ⋙ Φ` is isomorphic to a composite `B ⋙ T`.
-/

public section

namespace CategoryTheory.ShiftedHom

variable {C D E E' : Type*} [Category* C] [Category* D] [Category* E] [Category* E']
  {M : Type*} [AddMonoid M] [HasShift C M] [HasShift D M] [HasShift E M] [HasShift E' M]

/-- The image under `F` of the composite of `u : X' ⟶ X`, a shifted morphism `f : X ⟶ Y⟦a⟧` and
`v⟦a⟧` for `v : Y ⟶ Y'` is the composite of `F u`, the shifted morphism `f.map F : F X ⟶ (F Y)⟦a⟧`
and `(F v)⟦a⟧`. -/
lemma map_comp_shift_map {X X' Y Y' : C} {a : M} (u : X' ⟶ X) (f : ShiftedHom X Y a) (v : Y ⟶ Y')
    (F : C ⥤ D) [F.CommShift M] :
    ShiftedHom.map (X := X') (Y := Y') (u ≫ f ≫ v⟦a⟧') F =
      F.map u ≫ f.map F ≫ (F.map v)⟦a⟧' := by
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc,
    Functor.commShiftIso_hom_naturality]

/-- A natural transformation `τ : F ⟶ G` that commutes with the shifts is natural for shifted
morphisms `f : X ⟶ Y⟦a⟧`: `f.map F` followed by the shift by `a` of `τ` at `Y` is `τ` at `X`
followed by `f.map G`. -/
@[reassoc]
lemma map_comp_shift_app {X Y : C} {a : M} (f : ShiftedHom X Y a) {F G : C ⥤ D} (τ : F ⟶ G)
    [F.CommShift M] [G.CommShift M] [NatTrans.CommShift τ M] :
    f.map F ≫ (τ.app Y)⟦a⟧' = τ.app X ≫ f.map G := by
  simp only [ShiftedHom.map, Category.assoc, ← τ.naturality_assoc, τ.shift_app_comm a]

/-- Let `i : B ⋙ T ≅ T' ⋙ Φ` commute with the shifts, let `κ : T'(X) ≅ K` and `u : B(X) ≅ Z`, and
let `f : X ⟶ X⟦a⟧`.  The image under `Φ` of the conjugate of `T'(f)` by `κ`, read through the
isomorphism `Φ(K) ≅ T(Z)`, is the image under `T` of the conjugate of `B(f)` by `u`. -/
lemma map_conj_of_iso {X : C} {a : M} (f : ShiftedHom X X a) {B : C ⥤ D} {T : D ⥤ E}
    {T' : C ⥤ E'} {Φ : E' ⥤ E} [B.CommShift M] [T.CommShift M] [T'.CommShift M] [Φ.CommShift M]
    (i : B ⋙ T ≅ T' ⋙ Φ) [NatTrans.CommShift i.hom M] {K : E'} (κ : T'.obj X ≅ K) {Z : D}
    (u : B.obj X ≅ Z) :
    (Φ.mapIso κ.symm ≪≫ i.symm.app X ≪≫ T.mapIso u).inv ≫
        ShiftedHom.map (X := K) (Y := K) (κ.inv ≫ f.map T' ≫ κ.hom⟦a⟧') Φ ≫
        (Φ.mapIso κ.symm ≪≫ i.symm.app X ≪≫ T.mapIso u).hom⟦a⟧' =
      ShiftedHom.map (X := Z) (Y := Z) (u.inv ≫ f.map B ≫ u.hom⟦a⟧') T := by
  have h := map_comp_shift_app f i.hom
  rw [comp_map, comp_map] at h
  have hi : (i.hom.app X)⟦a⟧' ≫ (i.inv.app X)⟦a⟧' = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app]
    exact CategoryTheory.Functor.map_id _ _
  have h' : i.hom.app X ≫ (f.map T').map Φ ≫ (i.inv.app X)⟦a⟧' = (f.map B).map T := by
    rw [← reassoc_of% h, hi]
    exact Category.comp_id _
  have hκ : (Φ.map κ.hom)⟦a⟧' ≫ (Φ.map κ.inv)⟦a⟧' = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  rw [map_comp_shift_map, map_comp_shift_map, ← h']
  simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_inv,
    Iso.app_hom, Iso.symm_inv, Iso.symm_hom, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_map_assoc, reassoc_of% hκ]

end CategoryTheory.ShiftedHom
