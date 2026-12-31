/-
Added to AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316, by Pat Lank:
StacksFrontier/CategoryTheory/Limits/MapCocone.lean
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Images of colimit cocones under functors that are bijective on some morphisms

An essentially surjective functor that is bijective on the morphisms from the terms of a diagram and
surjective on those from its colimit preserves this colimit.
-/

public section

namespace CategoryTheory.Limits

variable {J C D : Type*} [Category* J] [Category* C] [Category* D]

/-- Let `F : C ⥤ D` be essentially surjective, and let `c` be a colimit cocone over `K : J ⥤ C`. If
`F` is bijective on the morphisms from the `K.obj j` and surjective on those from the point of `c`,
then `F.mapCocone c` is a colimit cocone. -/
theorem nonempty_isColimit_mapCocone_of_bijective {K : J ⥤ C} (F : C ⥤ D) [F.EssSurj]
    {c : Cocone K} (hc : IsColimit c)
    (hK : ∀ j Y, Function.Bijective (F.map : (K.obj j ⟶ Y) → (F.obj (K.obj j) ⟶ F.obj Y)))
    (hpt : ∀ Y, Function.Surjective (F.map : (c.pt ⟶ Y) → (F.obj c.pt ⟶ F.obj Y))) :
    Nonempty (IsColimit (F.mapCocone c)) := by
  refine ⟨IsColimit.ofExistsUnique fun s ↦ ?_⟩
  let e := F.objObjPreimageIso s.pt
  choose g hg using fun j ↦ (hK j _).surjective (s.ι.app j ≫ e.inv)
  have nat {i j : J} (φ : i ⟶ j) : K.map φ ≫ g j = g i ≫ 𝟙 _ := (hK i _).injective (by
    have h := s.w φ
    dsimp at h
    simp [hg, reassoc_of% h])
  let s' : Cocone K := ⟨F.objPreimage s.pt, { app := g, naturality := fun _ _ φ ↦ nat φ }⟩
  have hfac (j : J) : F.map (c.ι.app j) ≫ F.map (hc.desc s') = s.ι.app j ≫ e.inv := by
    rw [← F.map_comp, hc.fac, ← hg]
  refine ⟨F.map (hc.desc s') ≫ e.hom, fun j ↦
    (Category.assoc _ _ _).symm.trans (e.eq_comp_inv.mp (hfac j)), fun m hm ↦ ?_⟩
  obtain ⟨m', hm'⟩ := hpt _ (m ≫ e.inv)
  have h : m' = hc.desc s' := hc.uniq s' _ fun j ↦ (hK j _).injective (by
    rw [F.map_comp, hm', hg, ← hm j]
    exact (Category.assoc _ _ _).symm)
  rw [← h, hm', Category.assoc, e.inv_hom_id, Category.comp_id]

end CategoryTheory.Limits
