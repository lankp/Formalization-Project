/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Shift/DetectingCommShiftTwo.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Shift.DetectingCommShift
public import Mathlib.CategoryTheory.Shift.CommShiftTwo

/-!
# Detecting the commutation of a transformation of bifunctors with the shifts

A transformation of bifunctors that commute with the shifts commutes with them if it does so after
restriction, in both variables, along essentially surjective functors that commute with the shifts.
-/

@[expose] public section

namespace CategoryTheory.NatTrans

open Category CategoryTheory.Functor

universe v₁ v₂ v w₁ w₂ u₁ u₂ u t₁ t₂

variable {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v} D]
  {M : Type*} [AddCommMonoid M] [HasShift C₁ M] [HasShift C₂ M] [HasShift D M]
  {G₁ G₂ : C₁ ⥤ C₂ ⥤ D} (τ : G₁ ⟶ G₂) (h : CommShift₂Setup D M)
  [G₁.CommShift₂ h] [G₂.CommShift₂ h]

/-- Whether `τ.app X₁` commutes with the shift depends on `X₁` only up to isomorphism. -/
theorem commShift_app_of_iso {X₁ Y₁ : C₁} (e : X₁ ≅ Y₁)
    (hτ : NatTrans.CommShift (τ.app Y₁) M) : NatTrans.CommShift (τ.app X₁) M := by
  have := hτ
  have : NatTrans.CommShift (G₁.mapIso e).hom M :=
    Functor.CommShift₂.commShift_map (G := G₁) (h := h) e.hom
  have : NatTrans.CommShift (G₂.mapIso e).hom M :=
    Functor.CommShift₂.commShift_map (G := G₂) (h := h) e.hom
  refine commShift_of_eq_conj (G₁.mapIso e) (G₂.mapIso e) (τ.app Y₁) ?_
  exact (NatTrans.naturality_2 τ e).symm

/-- Whether `τ.flipApp X₂` commutes with the shift depends on `X₂` only up to isomorphism. -/
theorem commShift_flipApp_of_iso {X₂ Y₂ : C₂} (e : X₂ ≅ Y₂)
    (hτ : NatTrans.CommShift (τ.flipApp Y₂) M) : NatTrans.CommShift (τ.flipApp X₂) M := by
  have := hτ
  have : NatTrans.CommShift (G₁.flip.mapIso e).hom M :=
    Functor.CommShift₂.commShift_flip_map (G := G₁) (h := h) e.hom
  have : NatTrans.CommShift (G₂.flip.mapIso e).hom M :=
    Functor.CommShift₂.commShift_flip_map (G := G₂) (h := h) e.hom
  refine commShift_of_eq_conj (G₁.flip.mapIso e) (G₂.flip.mapIso e) (τ.flipApp Y₂) ?_
  exact (NatTrans.naturality_2 ((flipFunctor C₁ C₂ D).map τ) e).symm

namespace CommShift₂

variable {V₁ : Type t₁} {V₂ : Type t₂} [Category.{w₁} V₁] [Category.{w₂} V₂]
  [HasShift V₁ M] [HasShift V₂ M]

/-- `τ` commutes with the shifts in both variables if its restrictions along two essentially
surjective functors `q₁` and `q₂` do, at the objects of the images of `q₁` and `q₂`. -/
theorem of_essSurj (q₁ : V₁ ⥤ C₁) [q₁.EssSurj] [q₁.CommShift M]
    (q₂ : V₂ ⥤ C₂) [q₂.EssSurj] [q₂.CommShift M]
    (h₁ : ∀ K₁ : V₁, NatTrans.CommShift (Functor.whiskerLeft q₂ (τ.app (q₁.obj K₁))) M)
    (h₂ : ∀ K₂ : V₂, NatTrans.CommShift (Functor.whiskerLeft q₁ (τ.flipApp (q₂.obj K₂))) M) :
    NatTrans.CommShift₂ τ h where
  commShift_app X₁ :=
    commShift_app_of_iso τ h (q₁.objObjPreimageIso X₁).symm
      (commShift_of_whiskerLeft q₂ _ (h₁ (q₁.objPreimage X₁)))
  commShift_flipApp X₂ :=
    commShift_flipApp_of_iso τ h (q₂.objObjPreimageIso X₂).symm
      (commShift_of_whiskerLeft q₁ _ (h₂ (q₂.objPreimage X₂)))

end CommShift₂

end CategoryTheory.NatTrans

end
