/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Descent of limit cones along fully faithful functors

Let `F` be a fully faithful functor and `G` a diagram in its essential image whose limit is the
image of an object `X`. Then `G` is the image of a diagram with limit `X`. The same holds for a
functor
`C ⥤ T` that is an equivalence onto the category of objects over some object `Z` of `T`, and for
diagrams with a compatible family of morphisms to the image of an object of `C`.

## Main results

* `CategoryTheory.Functor.exists_isLimit_mapCone_of_essImage`: the descent along a fully faithful
  functor.
* `CategoryTheory.Functor.exists_isLimit_of_isLimit_over`: the descent along `C ≌ Over Z ⥤ T`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type*} {E : Type*} [Category* C] [Category* E] {J : Type*} [Category* J]

/-- Let `F` be a fully faithful functor and `G` a diagram in its essential image whose limit is the
image of `X`. Then `G` is the image of a diagram with a cone from `X`, whose image is the limit
cone. -/
theorem exists_isLimit_mapCone_of_essImage (F : C ⥤ E) [F.Full] [F.Faithful]
    {G : J ⥤ E} (hG : ∀ j, F.essImage (G.obj j)) {X : C} (π : (Functor.const J).obj (F.obj X) ⟶ G)
    (hπ : IsLimit (Cone.mk _ π)) :
    ∃ (K : J ⥤ C) (e : K ⋙ F ≅ G) (ρ : (Functor.const J).obj X ⟶ K),
      (∀ j, F.map (ρ.app j) ≫ e.hom.app j = π.app j) ∧
        Nonempty (IsLimit (F.mapCone (Cone.mk X ρ))) := by
  let e := essImage.liftFunctorCompIso G F hG
  let ρ : (Functor.const J).obj X ⟶ essImage.liftFunctor G F hG :=
    { app j := F.preimage (π.app j ≫ e.inv.app j)
      naturality i j g := F.map_injective (by
        have h := e.inv.naturality g
        have hπ' := π.naturality g
        simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.id_comp] at hπ'
        simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.id_comp,
          Functor.map_comp, Functor.map_preimage, Category.assoc, hπ']
        exact congrArg (π.app i ≫ ·) h) }
  have hρ j : F.map (ρ.app j) = π.app j ≫ e.inv.app j := F.map_preimage _
  exact ⟨_, e, ρ, fun j ↦ by simp [hρ],
    ⟨((IsLimit.postcomposeInvEquiv e _).symm hπ).ofIsoLimit
      (Cone.ext (Iso.refl _) (fun j ↦ by simp [hρ]))⟩⟩

/-- Let `L : C ⥤ T` be, up to isomorphism, an equivalence `C ≌ Over Z` followed by the forgetful
functor. Let `G` be a diagram in `T` with limit `L.obj X` and a compatible family of morphisms to
`L.obj Y` that induces the image of `f : X ⟶ Y`. Then `G` is the image of a diagram with limit `X`
and a compatible family of morphisms to `Y` that induces `f`. -/
theorem exists_isLimit_of_isLimit_over {T : Type*} [Category* T] {Z : T} (F : C ⥤ Over Z)
    [F.IsEquivalence] {L : C ⥤ T} (α : F ⋙ Over.forget Z ≅ L) [Nonempty J] {X Y : C} (f : X ⟶ Y)
    {G : J ⥤ T} (q : G ⟶ (Functor.const J).obj (L.obj Y)) (s : (Functor.const J).obj (L.obj X) ⟶ G)
    (hs : IsLimit (Cone.mk _ s)) (hsq : ∀ j, s.app j ≫ q.app j = L.map f) :
    ∃ (K : J ⥤ C) (t : K ⟶ (Functor.const J).obj Y) (p : (Functor.const J).obj X ⟶ K)
      (e : K ⋙ L ≅ G), Nonempty (IsLimit (Cone.mk X p)) ∧ p ≫ t = (Functor.const J).map f ∧
        ∀ j, L.map (t.app j) = e.hom.app j ≫ q.app j := by
  let q' : G ⟶ (Functor.const J).obj (F.obj Y).left := q ≫ (Functor.const J).map (α.inv.app Y)
  let s' : (Functor.const J).obj (F.obj X).left ⟶ G := (Functor.const J).map (α.hom.app X) ≫ s
  have hs' : IsLimit (Cone.mk _ s') := hs.ofIsoLimit (Cone.ext (α.app X).symm (by simp [s']))
  have hsq' j : s'.app j ≫ q'.app j = (F.map f).left := by
    simp [s', q', reassoc_of% (hsq j)]
  let A : J ⥤ Over Z := Over.lift G (q' ≫ (Functor.const J).map (F.obj Y).hom)
  let u j : A.obj j ⟶ F.obj Y := Over.homMk (q'.app j)
  have hu {i j : J} (g : i ⟶ j) : A.map g ≫ u j = u i :=
    Over.OverMorphism.ext ((q'.naturality g).trans (Category.comp_id _))
  have hA j : s'.app j ≫ (q' ≫ (Functor.const J).map (F.obj Y).hom).app j = (F.obj X).hom := by
    simp [reassoc_of% (hsq' j)]
  obtain ⟨K, e, p, hp, ⟨hlim⟩⟩ := F.exists_isLimit_mapCone_of_essImage
    (fun j ↦ EssSurj.mem_essImage F (A.obj j))
    (X := X) (Over.liftCone G _ (Cone.mk _ s') (F.obj X).hom hA).π
    (Over.isLimitLiftCone G _ (Cone.mk _ s') (F.obj X).hom hA hs')
  have ht j := F.map_preimage (e.hom.app j ≫ u j)
  refine ⟨K, { app j := F.preimage (e.hom.app j ≫ u j), naturality i j g := F.map_injective ?_ }, p,
    Functor.isoWhiskerLeft K α.symm ≪≫ Functor.isoWhiskerRight e (Over.forget Z),
    ⟨isLimitOfReflects F hlim⟩, NatTrans.ext (funext fun j ↦ F.map_injective ?_), fun j ↦ ?_⟩
  · have := e.hom.naturality_assoc g (u j)
    simpa [ht, hu] using this
  · have h : (F.map (p.app j) ≫ e.hom.app j) ≫ u j = F.map f :=
      Over.OverMorphism.ext ((congrArg (·.left ≫ q'.app j) (hp j)).trans (hsq' j))
    simpa [ht] using h
  · have h := NatIso.naturality_1 α (F.preimage (e.hom.app j ≫ u j))
    rw [Functor.comp_map, ht] at h
    have hq : q'.app j ≫ α.hom.app Y = q.app j := (Category.assoc _ _ _).trans
      ((congrArg (q.app j ≫ ·) (α.inv_hom_id_app Y)).trans (Category.comp_id _))
    exact h.symm.trans ((congrArg (α.inv.app (K.obj j) ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg ((e.hom.app j).left ≫ ·) hq))).trans (Category.assoc _ _ _).symm)

end CategoryTheory.Functor

end
