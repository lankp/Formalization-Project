/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Functor.Trifunctor
public import Mathlib.CategoryTheory.Whiskering

/-!
# Trifunctors along fully faithful precompositions, and comparisons of composite bifunctors

If precomposition with each of the functors `L₁`, `L₂`, `L₃` is fully faithful, so is precomposition
of trifunctors with `L₁`, `L₂` and `L₃` in the three variables.  This file also composes comparisons
of bifunctors: from morphisms `T (L₁ X) (L₂ Y) ⟶ L (t X Y)` for two bifunctors one obtains such
morphisms for their two composites.  They are used for derived functors of tensor products of
complexes, where `L₁`, `L₂`, `L` are localization functors.

## Main definitions

* `CategoryTheory.Functor.FullyFaithful.whiskeringLeft₃`: precomposition in three variables is fully
  faithful.
* `CategoryTheory.Functor.bifunctorComp₂₃Comparison`,
  `CategoryTheory.Functor.bifunctorComp₁₂Comparison`: the comparisons of the composites.

## Main results

* `CategoryTheory.Functor.trifunctor_app_eq_of_isIso`: equality of morphisms of trifunctors may be
  checked after resolutions of the three variables.
-/

@[expose] public section

namespace CategoryTheory.Functor

section FullyFaithful

variable {C₁ C₂ C₃ D₁ D₂ D₃ E : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [Category* D₁]
  [Category* D₂] [Category* D₃] [Category* E]

/-- If precomposition with `L₁`, `L₂` and `L₃` is fully faithful, then precomposition of trifunctors
with `L₁`, `L₂` and `L₃` in the three variables is fully faithful. -/
def FullyFaithful.whiskeringLeft₃ {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L₃ : C₃ ⥤ D₃}
    (h₁ : ((whiskeringLeft C₁ D₁ (C₂ ⥤ C₃ ⥤ E)).obj L₁).FullyFaithful)
    (h₂ : ((whiskeringLeft C₂ D₂ (C₃ ⥤ E)).obj L₂).FullyFaithful)
    (h₃ : ((whiskeringLeft C₃ D₃ E).obj L₃).FullyFaithful) :
    ((((CategoryTheory.Functor.whiskeringLeft₃ E).obj L₁).obj L₂).obj L₃).FullyFaithful :=
  (((h₃.whiskeringRight D₂).comp h₂).whiskeringRight D₁).comp h₁

end FullyFaithful

section Comparison

variable {K₁ K₂ K₃ K₁₂ K₂₃ K D₁ D₂ D₃ D₁₂ D₂₃ D : Type*} [Category* K₁] [Category* K₂]
  [Category* K₃] [Category* K₁₂] [Category* K₂₃] [Category* K] [Category* D₁] [Category* D₂]
  [Category* D₃] [Category* D₁₂] [Category* D₂₃] [Category* D]
  {L₁ : K₁ ⥤ D₁} {L₂ : K₂ ⥤ D₂} {L₃ : K₃ ⥤ D₃} {L₁₂ : K₁₂ ⥤ D₁₂} {L₂₃ : K₂₃ ⥤ D₂₃} {L : K ⥤ D}

/-- For comparisons `T (L₁ X) (L₂₃ Y) ⟶ L (t X Y)` and `T' (L₂ X) (L₃ Y) ⟶ L₂₃ (t' X Y)`, the
comparison `T (L₁ X) (T' (L₂ Y) (L₃ Z)) ⟶ L (t X (t' Y Z))`. -/
def bifunctorComp₂₃Comparison {T : D₁ ⥤ D₂₃ ⥤ D} {T' : D₂ ⥤ D₃ ⥤ D₂₃} {t : K₁ ⥤ K₂₃ ⥤ K}
    {t' : K₂ ⥤ K₃ ⥤ K₂₃}
    (c : L₁ ⋙ T ⋙ (whiskeringLeft _ _ _).obj L₂₃ ⟶ t ⋙ (whiskeringRight _ _ _).obj L)
    (c' : L₂ ⋙ T' ⋙ (whiskeringLeft _ _ _).obj L₃ ⟶ t' ⋙ (whiskeringRight _ _ _).obj L₂₃) :
    ((((CategoryTheory.Functor.whiskeringLeft₃ D).obj L₁).obj L₂).obj L₃).obj
        (bifunctorComp₂₃ T T') ⟶
      (postcompose₃.obj L).obj (bifunctorComp₂₃ t t') where
  app X :=
    { app Y :=
        { app Z := (T.obj (L₁.obj X)).map ((c'.app Y).app Z) ≫ (c.app X).app ((t'.obj Y).obj Z)
          naturality _ _ h := by
            have h₁ := (c'.app Y).naturality h
            have h₂ := (c.app X).naturality ((t'.obj Y).map h)
            dsimp at h₁ h₂ ⊢
            rw [← map_comp_assoc, h₁, map_comp_assoc, h₂, Category.assoc] }
      naturality Y Y' g := by
        ext Z
        have h₁ := congr_app (c'.naturality g) Z
        have h₂ := (c.app X).naturality ((t'.map g).app Z)
        dsimp at h₁ h₂ ⊢
        rw [← map_comp_assoc, h₁, map_comp_assoc, h₂, Category.assoc] }
  naturality X X' f := by
    ext Y Z
    have h₁ := (T.map (L₁.map f)).naturality ((c'.app Y).app Z)
    have h₂ := congr_app (c.naturality f) ((t'.obj Y).obj Z)
    dsimp at h₁ h₂ ⊢
    rw [← reassoc_of% h₁, h₂, Category.assoc]

/-- The components of the comparison `T (L₁ X) (T' (L₂ Y) (L₃ Z)) ⟶ L (t X (t' Y Z))`: the image
under `T (L₁ X)` of the comparison `c'` at `Y` and `Z`, followed by the comparison `c` at `X` and
`t' Y Z`. -/
@[simp]
lemma bifunctorComp₂₃Comparison_app_app_app {T : D₁ ⥤ D₂₃ ⥤ D} {T' : D₂ ⥤ D₃ ⥤ D₂₃}
    {t : K₁ ⥤ K₂₃ ⥤ K} {t' : K₂ ⥤ K₃ ⥤ K₂₃}
    (c : L₁ ⋙ T ⋙ (whiskeringLeft _ _ _).obj L₂₃ ⟶ t ⋙ (whiskeringRight _ _ _).obj L)
    (c' : L₂ ⋙ T' ⋙ (whiskeringLeft _ _ _).obj L₃ ⟶ t' ⋙ (whiskeringRight _ _ _).obj L₂₃)
    (X : K₁) (Y : K₂) (Z : K₃) :
    (((bifunctorComp₂₃Comparison c c').app X).app Y).app Z =
      (T.obj (L₁.obj X)).map ((c'.app Y).app Z) ≫ (c.app X).app ((t'.obj Y).obj Z) :=
  rfl

/-- For comparisons `T (L₁₂ X) (L₃ Y) ⟶ L (t X Y)` and `T' (L₁ X) (L₂ Y) ⟶ L₁₂ (t' X Y)`, the
comparison `T (T' (L₁ X) (L₂ Y)) (L₃ Z) ⟶ L (t (t' X Y) Z)`. -/
def bifunctorComp₁₂Comparison {T : D₁₂ ⥤ D₃ ⥤ D} {T' : D₁ ⥤ D₂ ⥤ D₁₂} {t : K₁₂ ⥤ K₃ ⥤ K}
    {t' : K₁ ⥤ K₂ ⥤ K₁₂}
    (c : L₁₂ ⋙ T ⋙ (whiskeringLeft _ _ _).obj L₃ ⟶ t ⋙ (whiskeringRight _ _ _).obj L)
    (c' : L₁ ⋙ T' ⋙ (whiskeringLeft _ _ _).obj L₂ ⟶ t' ⋙ (whiskeringRight _ _ _).obj L₁₂) :
    ((((CategoryTheory.Functor.whiskeringLeft₃ D).obj L₁).obj L₂).obj L₃).obj
        (bifunctorComp₁₂ T' T) ⟶
      (postcompose₃.obj L).obj (bifunctorComp₁₂ t' t) where
  app X :=
    { app Y :=
        { app Z := (T.map ((c'.app X).app Y)).app (L₃.obj Z) ≫ (c.app ((t'.obj X).obj Y)).app Z
          naturality _ _ h := by
            have h₁ := (T.map ((c'.app X).app Y)).naturality (L₃.map h)
            have h₂ := (c.app ((t'.obj X).obj Y)).naturality h
            dsimp at h₁ h₂ ⊢
            rw [reassoc_of% h₁, h₂, Category.assoc] }
      naturality Y Y' g := by
        ext Z
        have h₁ := (c'.app X).naturality g
        have h₂ := congr_app (c.naturality ((t'.obj X).map g)) Z
        dsimp at h₁ h₂ ⊢
        rw [← NatTrans.comp_app_assoc, ← map_comp, h₁, map_comp, NatTrans.comp_app_assoc, h₂,
          Category.assoc] }
  naturality X X' f := by
    ext Y Z
    have h₁ := congr_app (c'.naturality f) Y
    have h₂ := congr_app (c.naturality ((t'.map f).app Y)) Z
    dsimp at h₁ h₂ ⊢
    rw [← NatTrans.comp_app_assoc, ← map_comp, h₁, map_comp, NatTrans.comp_app_assoc, h₂,
      Category.assoc]

/-- The components of the comparison `T (T' (L₁ X) (L₂ Y)) (L₃ Z) ⟶ L (t (t' X Y) Z)`: the image
under `T (-) (L₃ Z)` of the comparison `c'` at `X` and `Y`, followed by the comparison `c` at
`t' X Y` and `Z`. -/
@[simp]
lemma bifunctorComp₁₂Comparison_app_app_app {T : D₁₂ ⥤ D₃ ⥤ D} {T' : D₁ ⥤ D₂ ⥤ D₁₂}
    {t : K₁₂ ⥤ K₃ ⥤ K} {t' : K₁ ⥤ K₂ ⥤ K₁₂}
    (c : L₁₂ ⋙ T ⋙ (whiskeringLeft _ _ _).obj L₃ ⟶ t ⋙ (whiskeringRight _ _ _).obj L)
    (c' : L₁ ⋙ T' ⋙ (whiskeringLeft _ _ _).obj L₂ ⟶ t' ⋙ (whiskeringRight _ _ _).obj L₁₂)
    (X : K₁) (Y : K₂) (Z : K₃) :
    (((bifunctorComp₁₂Comparison c c').app X).app Y).app Z =
      (T.map ((c'.app X).app Y)).app (L₃.obj Z) ≫ (c.app ((t'.obj X).obj Y)).app Z :=
  rfl

end Comparison

section Ext

variable {K₁ K₂ K₃ D : Type*} [Category* K₁] [Category* K₂] [Category* K₃] [Category* D]
  {F G : K₁ ⥤ K₂ ⥤ K₃ ⥤ D}

/-- Two morphisms of trifunctors which agree at `(X, Y, Z)` agree at `(X', Y', Z')` if there are
morphisms `X ⟶ X'`, `Y ⟶ Y'` and `Z ⟶ Z'` which the first trifunctor carries to isomorphisms. -/
lemma trifunctor_app_eq_of_isIso {σ τ : F ⟶ G} {X X' : K₁} {Y Y' : K₂} {Z Z' : K₃}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'} (_ : IsIso (((F.map f).app Y).app Z))
    (_ : IsIso (((F.obj X').map g).app Z)) (_ : IsIso (((F.obj X').obj Y').map h))
    (w : ((σ.app X).app Y).app Z = ((τ.app X).app Y).app Z) :
    ((σ.app X').app Y').app Z' = ((τ.app X').app Y').app Z' := by
  have w₁ : ((σ.app X').app Y).app Z = ((τ.app X').app Y).app Z := by
    have hσ := congr_app (congr_app (σ.naturality f) Y) Z
    have hτ := congr_app (congr_app (τ.naturality f) Y) Z
    simp only [NatTrans.comp_app] at hσ hτ
    rw [← cancel_epi (((F.map f).app Y).app Z), hσ, hτ, w]
  have w₂ : ((σ.app X').app Y').app Z = ((τ.app X').app Y').app Z := by
    have hσ := congr_app ((σ.app X').naturality g) Z
    have hτ := congr_app ((τ.app X').naturality g) Z
    simp only [NatTrans.comp_app] at hσ hτ
    rw [← cancel_epi (((F.obj X').map g).app Z), hσ, hτ, w₁]
  rw [← cancel_epi (((F.obj X').obj Y').map h), ((σ.app X').app Y').naturality,
    ((τ.app X').app Y').naturality, w₂]

end Ext

end CategoryTheory.Functor
