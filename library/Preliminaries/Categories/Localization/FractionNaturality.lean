/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.NatIso

/-!
# Natural families of morphisms on the image of a localization functor

Let `Q : C ⥤ D` be a functor and `P` a property of objects of `C` such that every morphism between
the images of objects with the property is a fraction of morphisms between such objects.  A family
of morphisms between the values of two bifunctors on `D`, defined through chosen objects with the
property that represent the objects of `D`, is natural if it is natural for the morphisms of `C`.

## Main results

* `CategoryTheory.Functor.naturality_of_fractions`: naturality for all morphisms between the images
  of objects with the property.
* `CategoryTheory.Functor.naturality_of_representatives`: naturality for all morphisms of `D`.

## Tags

localization, fraction, natural transformation
-/

public section

namespace CategoryTheory.Functor

variable {C D A : Type*} [Category* C] [Category* D] [Category* A] (Q : C ⥤ D) (P : C → Prop)
  {G H : D ⥤ D ⥤ A}

/-- Let `N` be a family of morphisms between the values of two bifunctors at the images `Q(K)` of
the objects `K` with a property `P`, natural for the morphisms `Q(g)`.  If every morphism between
such images is a fraction of morphisms between objects with the property, then `N` is natural for
all morphisms. -/
theorem naturality_of_fractions
    (hP : ∀ {K K' : C}, P K → P K' → ∀ f : Q.obj K ⟶ Q.obj K', ∃ (L : C) (_ : P L) (s : L ⟶ K)
      (g : L ⟶ K'), IsIso (Q.map s) ∧ Q.map s ≫ f = Q.map g)
    (N : ∀ K L, P K → P L →
      ((G.obj (Q.obj K)).obj (Q.obj L) ⟶ (H.obj (Q.obj K)).obj (Q.obj L)))
    (hN : ∀ {K K' L L' : C} (hK : P K) (hK' : P K') (hL : P L) (hL' : P L') (a : K ⟶ K')
      (b : L ⟶ L'), (G.map (Q.map a)).app _ ≫ (G.obj _).map (Q.map b) ≫ N K' L' hK' hL' =
        N K L hK hL ≫ (H.map (Q.map a)).app _ ≫ (H.obj _).map (Q.map b))
    {K K' L L' : C} (hK : P K) (hK' : P K') (hL : P L) (hL' : P L') (f : Q.obj K ⟶ Q.obj K')
    (g : Q.obj L ⟶ Q.obj L') :
    (G.map f).app _ ≫ (G.obj _).map g ≫ N K' L' hK' hL' =
      N K L hK hL ≫ (H.map f).app _ ≫ (H.obj _).map g := by
  obtain ⟨K₀, hK₀, s, a, hs, ha⟩ := hP hK hK' f
  obtain ⟨L₀, hL₀, t, b, ht, hb⟩ := hP hL hL' g
  have h₁ := hN hK₀ hK hL₀ hL s t
  have h₂ := hN hK₀ hK' hL₀ hL' a b
  rw [← ha, ← hb] at h₂
  have := hs
  have := ht
  rw [← cancel_epi ((G.obj (Q.obj K)).map (Q.map t)),
    ← cancel_epi ((G.map (Q.map s)).app (Q.obj L₀))]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]
    at h₁ h₂ ⊢
  rw [reassoc_of% h₁]
  simpa using h₂

/-- The map of a bifunctor for a pair of morphisms is compatible with composition. -/
theorem map_app_comp_map_comp (B : D ⥤ D ⥤ A) {E E' E'' F F' F'' : D} (f : E ⟶ E')
    (f' : E' ⟶ E'') (g : F ⟶ F') (g' : F' ⟶ F'') :
    ((B.map f).app F ≫ (B.obj E').map g) ≫ (B.map f').app F' ≫ (B.obj E'').map g' =
      (B.map (f ≫ f')).app F ≫ (B.obj E'').map (g ≫ g') := by
  simp

/-- In the situation of `CategoryTheory.Functor.naturality_of_fractions`, let `m(E)` be an object
with the property and `ε(E)` an isomorphism from `Q(m(E))` to `E`, for every object `E` of `D`.  The
morphisms between the values of the bifunctors at all objects that are obtained from `N` by the
isomorphisms `ε` are natural. -/
theorem naturality_of_representatives
    (hP : ∀ {K K' : C}, P K → P K' → ∀ f : Q.obj K ⟶ Q.obj K', ∃ (L : C) (_ : P L) (s : L ⟶ K)
      (g : L ⟶ K'), IsIso (Q.map s) ∧ Q.map s ≫ f = Q.map g)
    (N : ∀ K L, P K → P L →
      ((G.obj (Q.obj K)).obj (Q.obj L) ⟶ (H.obj (Q.obj K)).obj (Q.obj L)))
    (hN : ∀ {K K' L L' : C} (hK : P K) (hK' : P K') (hL : P L) (hL' : P L') (a : K ⟶ K')
      (b : L ⟶ L'), (G.map (Q.map a)).app _ ≫ (G.obj _).map (Q.map b) ≫ N K' L' hK' hL' =
        N K L hK hL ≫ (H.map (Q.map a)).app _ ≫ (H.obj _).map (Q.map b))
    (m : D → C) (hm : ∀ E, P (m E)) (ε : ∀ E, Q.obj (m E) ≅ E) {E E' F F' : D} (f : E ⟶ E')
    (g : F ⟶ F') :
    (G.map f).app F ≫ (G.obj E').map g ≫ (G.map (ε E').inv).app F' ≫ (G.obj _).map (ε F').inv ≫
        N _ _ (hm E') (hm F') ≫ (H.map (ε E').hom).app _ ≫ (H.obj E').map (ε F').hom =
      ((G.map (ε E).inv).app F ≫ (G.obj _).map (ε F).inv ≫ N _ _ (hm E) (hm F) ≫
        (H.map (ε E).hom).app _ ≫ (H.obj E).map (ε F).hom) ≫
          (H.map f).app F ≫ (H.obj E').map g := by
  have h := naturality_of_fractions Q P hP N hN (hm E) (hm E') (hm F) (hm F')
    ((ε E).hom ≫ f ≫ (ε E').inv) ((ε F).hom ≫ g ≫ (ε F').inv)
  have h₁ : (G.map f).app F ≫ (G.obj E').map g ≫ (G.map (ε E').inv).app F' ≫
      (G.obj _).map (ε F').inv = ((G.map (ε E).inv).app F ≫ (G.obj _).map (ε F).inv) ≫
        (G.map ((ε E).hom ≫ f ≫ (ε E').inv)).app _ ≫
          (G.obj _).map ((ε F).hom ≫ g ≫ (ε F').inv) := by
    rw [map_app_comp_map_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
      ← map_app_comp_map_comp, Category.assoc]
  have h₂ : ((H.map (ε E).hom).app _ ≫ (H.obj E).map (ε F).hom) ≫ (H.map f).app F ≫
      (H.obj E').map g = ((H.map ((ε E).hom ≫ f ≫ (ε E').inv)).app _ ≫
        (H.obj _).map ((ε F).hom ≫ g ≫ (ε F').inv)) ≫
          (H.map (ε E').hom).app _ ≫ (H.obj E').map (ε F').hom := by
    rw [map_app_comp_map_comp, map_app_comp_map_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [Category.assoc] at h h₁ h₂ ⊢
  rw [h₂, reassoc_of% h₁, reassoc_of% h]

end CategoryTheory.Functor
