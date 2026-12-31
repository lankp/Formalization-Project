/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Shift/CommShiftTwoWhisker.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Shift.CommShiftTwoPostcomp

/-!
# Whiskering a transformation of bifunctors that commutes with the shifts

The whiskerings of a transformation of bifunctors that commutes with the shifts in both variables,
`CategoryTheory.NatTrans.CommShift₂`, commute with them, for functors and transformations in each
variable and in the target. -/

@[expose] public section

namespace CategoryTheory.NatTrans.CommShift₂

open Category _root_.CategoryTheory.Functor

universe v₁ v₂ v₁' v₂' v v' u₁ u₂ u₁' u₂' u u'

section Precomp

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₁' : Type u₁'} {C₂' : Type u₂'} {D : Type u}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₁'} C₁'] [Category.{v₂'} C₂']
  [Category.{v} D] {M : Type*} [AddCommMonoid M]
  [HasShift C₁ M] [HasShift C₂ M] [HasShift C₁' M] [HasShift C₂' M] [HasShift D M]

/-- A bifunctor `G` that commutes with the shifts carries a transformation `α : F ⟶ F'` in the first
variable that commutes with the shift to one that commutes with the shifts. -/
instance whiskerRight_bifunctor (G : C₁ ⥤ C₂ ⥤ D) (h : CommShift₂Setup D M) [G.CommShift₂ h]
    {F F' : C₁' ⥤ C₁} [F.CommShift M] [F'.CommShift M] (α : F ⟶ F')
    [NatTrans.CommShift α M] :
    NatTrans.CommShift₂ (Functor.whiskerRight α G) h where
  commShift_app K₁ := inferInstanceAs (NatTrans.CommShift (G.map (α.app K₁)) M)
  commShift_flipApp X₂ :=
    inferInstanceAs (NatTrans.CommShift (Functor.whiskerRight α (G.flip.obj X₂)) M)

/-- A bifunctor `G` that commutes with the shifts carries a transformation `β : F ⟶ F'` in the
second variable that commutes with the shift to one that commutes with the shifts. -/
instance whiskerLeft_bifunctor (G : C₁ ⥤ C₂ ⥤ D) (h : CommShift₂Setup D M) [G.CommShift₂ h]
    {F F' : C₂' ⥤ C₂} [F.CommShift M] [F'.CommShift M] (β : F ⟶ F')
    [NatTrans.CommShift β M] :
    NatTrans.CommShift₂ (Functor.whiskerLeft G ((Functor.whiskeringLeft C₂' C₂ D).map β)) h where
  commShift_app X₁ :=
    inferInstanceAs (NatTrans.CommShift (Functor.whiskerRight β (G.obj X₁)) M)
  commShift_flipApp K₂ :=
    inferInstanceAs (NatTrans.CommShift (G.flip.map (β.app K₂)) M)

/-- The restriction of `τ` along a functor in the first variable commutes with the shifts if `τ`
does. -/
instance whiskerLeft_precomp₁ (q₁ : C₁' ⥤ C₁) [q₁.CommShift M] {G₁ G₂ : C₁ ⥤ C₂ ⥤ D}
    (h : CommShift₂Setup D M) [G₁.CommShift₂ h] [G₂.CommShift₂ h] (τ : G₁ ⟶ G₂)
    [NatTrans.CommShift₂ τ h] :
    NatTrans.CommShift₂ (Functor.whiskerLeft q₁ τ) h where
  commShift_app K₁ := inferInstanceAs (NatTrans.CommShift (τ.app (q₁.obj K₁)) M)
  commShift_flipApp X₂ :=
    inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft q₁ (τ.flipApp X₂)) M)

/-- The restriction of `τ` along a functor in the second variable commutes with the shifts if `τ`
does. -/
instance whiskerRight_precomp₂ (q₂ : C₂' ⥤ C₂) [q₂.CommShift M] {G₁ G₂ : C₁ ⥤ C₂ ⥤ D}
    (h : CommShift₂Setup D M) [G₁.CommShift₂ h] [G₂.CommShift₂ h] (τ : G₁ ⟶ G₂)
    [NatTrans.CommShift₂ τ h] :
    NatTrans.CommShift₂
      (Functor.whiskerRight τ ((Functor.whiskeringLeft C₂' C₂ D).obj q₂)) h where
  commShift_app X₁ :=
    inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft q₂ (τ.app X₁)) M)
  commShift_flipApp K₂ :=
    inferInstanceAs (NatTrans.CommShift (τ.flipApp (q₂.obj K₂)) M)

end Precomp

section Postcomp

variable {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u} {D' : Type u'}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v} D] [Category.{v'} D']
  [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift D ℤ] [HasShift D' ℤ]
  [Preadditive D] [Preadditive D'] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive]

/-- The composite of `τ` with an additive functor of the target commutes with the shifts by `ℤ` if
`τ` does. -/
instance whiskerRight_functorInt {G₁ G₂ : C₁ ⥤ C₂ ⥤ D} [G₁.CommShift₂Int] [G₂.CommShift₂Int]
    (τ : G₁ ⟶ G₂) [NatTrans.CommShift₂Int τ] (H : D ⥤ D') [H.CommShift ℤ] [H.Additive] :
    NatTrans.CommShift₂Int
      (Functor.whiskerRight τ ((Functor.whiskeringRight C₂ D D').obj H)) where
  commShift_app X₁ :=
    inferInstanceAs (NatTrans.CommShift (Functor.whiskerRight (τ.app X₁) H) ℤ)
  commShift_flipApp X₂ :=
    inferInstanceAs (NatTrans.CommShift (Functor.whiskerRight (τ.flipApp X₂) H) ℤ)

/-- A transformation of additive functors of the target that commutes with the shift by `ℤ`,
precomposed with a bifunctor that commutes with the shifts, commutes with the shifts. -/
instance whiskerLeft_functorInt (B : C₁ ⥤ C₂ ⥤ D) [B.CommShift₂Int] {H H' : D ⥤ D'}
    [H.CommShift ℤ] [H'.CommShift ℤ] [H.Additive] [H'.Additive] (η : H ⟶ H')
    [NatTrans.CommShift η ℤ] :
    NatTrans.CommShift₂Int
      (Functor.whiskerLeft B ((Functor.whiskeringRight C₂ D D').map η)) where
  commShift_app X₁ :=
    inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft (B.obj X₁) η) ℤ)
  commShift_flipApp X₂ :=
    inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft (B.flip.obj X₂) η) ℤ)

end Postcomp

end CategoryTheory.NatTrans.CommShift₂

end
