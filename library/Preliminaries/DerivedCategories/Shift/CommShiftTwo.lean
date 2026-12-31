/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Shift.CommShiftTwo

/-!
# Shifted endomorphisms of a unit act on the identity functor

Let `G : C₁ ⥤ C ⥤ C` be a bifunctor that commutes with the shifts in both variables, and let `X`
be an object of `C₁` with an isomorphism `e : G.obj X ≅ 𝟭 C`: the object `X` is a unit for the
action of `C₁` on `C` given by `G`.  A morphism `x : X ⟶ X⟦m⟧` then induces a morphism
`Y ⟶ Y⟦m⟧` for every object `Y` of `C`, natural in `Y`.  When `e` commutes with the shifts,
this morphism at `Y⟦n⟧` is the shift of the morphism at `Y`, up to the exchange of the two
shifts and the sign of the bifunctor.

## Main definitions

* `CategoryTheory.Functor.shiftObjIso`: the isomorphism of functors
  `G.obj (X₁⟦m⟧) ≅ G.obj X₁ ⋙ shiftFunctor D m`, for a bifunctor `G` commuting with the shifts.
* `CategoryTheory.Functor.unitShiftedHomAction`: the morphism `Y ⟶ Y⟦m⟧` induced by
  `x : X ⟶ X⟦m⟧`.

## Main results

* `CategoryTheory.Functor.unitShiftedHomAction_naturality`: it is natural in `Y`.
* `CategoryTheory.Functor.unitShiftedHomAction_shift`: its compatibility with the shifts.
* `CategoryTheory.Functor.unitShiftedHomAction_add`,
  `CategoryTheory.Functor.unitShiftedHomAction_smul`: it is additive and linear in `x`.
* `CategoryTheory.Functor.unitShiftedHomAction_shift_of_even`: for shifts by `ℤ` and `m` even,
  the morphism at `Y⟦n⟧` is the shift of the morphism at `Y` followed by `Y⟦m⟧⟦n⟧ ≅ Y⟦n⟧⟦m⟧`.
-/

@[expose] public section

open CategoryTheory Category

noncomputable section

namespace CategoryTheory.Functor

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
  {M : Type*} [AddCommMonoid M] [HasShift C₁ M] [HasShift C₂ M] [HasShift D M]

/-- For a bifunctor `G : C₁ ⥤ C₂ ⥤ D` that commutes with the shifts in both variables, the
isomorphism `G.obj (X₁⟦m⟧) ≅ G.obj X₁ ⋙ shiftFunctor D m` of functors `C₂ ⥤ D`: the commutation
with the shift in the first variable, which is natural in the second. -/
@[simps!]
def shiftObjIso (G : C₁ ⥤ C₂ ⥤ D) (h : CommShift₂Setup D M) [G.CommShift₂ h] (X₁ : C₁) (m : M) :
    G.obj (X₁⟦m⟧) ≅ G.obj X₁ ⋙ shiftFunctor D m :=
  NatIso.ofComponents (fun X₂ ↦ ((G.flip.obj X₂).commShiftIso m).app X₁) fun g ↦
    (NatTrans.shift_app_comm (G.flip.map g) m X₁).symm

variable {C : Type*} [Category C] [HasShift C M]
  (G : C₁ ⥤ C ⥤ C) (h : CommShift₂Setup C M) [G.CommShift₂ h]
  {X : C₁} (e : G.obj X ≅ 𝟭 C)

/-- Let `G : C₁ ⥤ C ⥤ C` commute with the shifts in both variables and let `e : G.obj X ≅ 𝟭 C`.
A morphism `x : X ⟶ X⟦m⟧` induces the morphism
`Y ≅ G(X, Y) ⟶ G(X⟦m⟧, Y) ≅ G(X, Y)⟦m⟧ ≅ Y⟦m⟧` for every object `Y` of `C`. -/
def unitShiftedHomAction {m : M} (x : X ⟶ X⟦m⟧) (Y : C) : Y ⟶ Y⟦m⟧ :=
  e.inv.app Y ≫ (G.map x).app Y ≫ (shiftObjIso G h X m).hom.app Y ≫ (e.hom.app Y)⟦m⟧'

/-- The morphism `Y ⟶ Y⟦m⟧` induced by `x : X ⟶ X⟦m⟧` is the composite
`Y ≅ G(X, Y) ⟶ G(X⟦m⟧, Y) ≅ G(X, Y)⟦m⟧ ≅ Y⟦m⟧`, whose third arrow is the commutation of `G(-, Y)`
with the shift. -/
lemma unitShiftedHomAction_eq {m : M} (x : X ⟶ X⟦m⟧) (Y : C) :
    unitShiftedHomAction G h e x Y = e.inv.app Y ≫ (G.map x).app Y ≫
      ((G.flip.obj Y).commShiftIso m).hom.app X ≫ (e.hom.app Y)⟦m⟧' :=
  rfl

/-- The morphisms `Y ⟶ Y⟦m⟧` induced by a morphism `x : X ⟶ X⟦m⟧` of a unit `X` for the bifunctor
`G` are natural in `Y`. -/
@[reassoc]
lemma unitShiftedHomAction_naturality {m : M} (x : X ⟶ X⟦m⟧) {Y Z : C} (f : Y ⟶ Z) :
    f ≫ unitShiftedHomAction G h e x Z = unitShiftedHomAction G h e x Y ≫ f⟦m⟧' := by
  have h₁ := e.inv.naturality f
  have h₂ := (G.map x).naturality f
  have h₃ := (shiftObjIso G h X m).hom.naturality f
  have h₄ := e.hom.naturality f
  dsimp at h₁ h₂ h₃ h₄
  simp only [unitShiftedHomAction, assoc, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃,
    ← Functor.map_comp, h₄]

/-- The morphism induced by `x : X ⟶ X⟦m⟧` at `Y⟦n⟧` is the shift of the morphism at `Y`, up to
the isomorphism `Y⟦n⟧⟦m⟧ ≅ Y⟦m⟧⟦n⟧` and the sign of the bifunctor. -/
lemma unitShiftedHomAction_shift [NatTrans.CommShift e.hom M] {m : M} (x : X ⟶ X⟦m⟧) (Y : C)
    (n : M) :
    unitShiftedHomAction G h e x (Y⟦n⟧) ≫ (shiftComm Y m n).inv ≫ (h.ε m n).val.app _ =
      (unitShiftedHomAction G h e x Y)⟦n⟧' := by
  have h₁ : e.hom.app (Y⟦n⟧) = ((G.obj X).commShiftIso n).hom.app Y ≫ (e.hom.app Y)⟦n⟧' := by
    simpa using (NatTrans.shift_app_comm e.hom n Y).symm
  have h₁' : e.inv.app (Y⟦n⟧) = (e.inv.app Y)⟦n⟧' ≫ ((G.obj X).commShiftIso n).inv.app Y := by
    rw [← cancel_mono (e.hom.app (Y⟦n⟧)), Iso.inv_hom_id_app, h₁, assoc, Iso.inv_hom_id_app_assoc,
      ← Functor.map_comp, Iso.inv_hom_id_app]
    simp
  have h₂ := NatTrans.shift_app_comm (G.map x) n Y
  have h₃ := G.commShift₂_comm h X Y m n
  have h₄ : (e.hom.app Y)⟦n⟧'⟦m⟧' ≫ (shiftComm Y m n).inv =
      (shiftComm ((G.obj X).obj Y) m n).inv ≫ (e.hom.app Y)⟦m⟧'⟦n⟧' :=
    (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2
      (shiftComm_hom_comp (e.hom.app Y) m n)).trans (assoc _ _ _).symm)
  have h₅ := (h.ε m n).val.naturality ((e.hom.app Y)⟦m⟧'⟦n⟧')
  dsimp at h₂ h₅
  simp only [unitShiftedHomAction, shiftObjIso_hom_app, h₁, h₁', assoc, Functor.map_comp]
  rw [reassoc_of% h₄, h₅, ← reassoc_of% h₃, ← reassoc_of% h₂, Iso.inv_hom_id_app_assoc]

section Preadditive

variable [Preadditive C₁] [Preadditive C]

/-- The morphism `Y ⟶ Y⟦m⟧` induced by a morphism `x : X ⟶ X⟦m⟧` of a unit `X` for the bifunctor `G`
is additive in `x`, if `G` is additive in its first variable. -/
lemma unitShiftedHomAction_add [∀ Y : C, (G.flip.obj Y).Additive] {m : M} (x y : X ⟶ X⟦m⟧)
    (Y : C) :
    unitShiftedHomAction G h e (x + y) Y =
      unitShiftedHomAction G h e x Y + unitShiftedHomAction G h e y Y := by
  have h₁ : (G.map (x + y)).app Y = (G.map x).app Y + (G.map y).app Y :=
    (G.flip.obj Y).map_add
  simp [unitShiftedHomAction, h₁]

variable {S : Type*} [Semiring S] [CategoryTheory.Linear S C₁] [CategoryTheory.Linear S C]
  [∀ Y : C, (G.flip.obj Y).Linear S]

/-- The morphism `Y ⟶ Y⟦m⟧` induced by a morphism `x : X ⟶ X⟦m⟧` of a unit `X` for the bifunctor `G`
is compatible with the multiplication of `x` by scalars, if `G` is linear in its first variable. -/
lemma unitShiftedHomAction_smul {m : M} (s : S) (x : X ⟶ X⟦m⟧) (Y : C) :
    unitShiftedHomAction G h e (s • x) Y = s • unitShiftedHomAction G h e x Y := by
  have h₁ : (G.map (s • x)).app Y = s • (G.map x).app Y :=
    CategoryTheory.Functor.map_smul (G.flip.obj Y) s x
  simp [unitShiftedHomAction, h₁]

end Preadditive

end CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {C₁ C : Type*} [Category C₁] [Category C] [HasShift C₁ ℤ] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] (G : C₁ ⥤ C ⥤ C) [G.CommShift₂Int]
  {X : C₁} (e : G.obj X ≅ 𝟭 C)

/-- For shifts by `ℤ` and an even degree `m`, the morphism induced by `x : X ⟶ X⟦m⟧` at `Y⟦n⟧`
is the shift of the morphism at `Y` followed by the isomorphism `Y⟦m⟧⟦n⟧ ≅ Y⟦n⟧⟦m⟧`. -/
lemma unitShiftedHomAction_shift_of_even [NatTrans.CommShift e.hom ℤ] {m : ℤ} (hm : Even m)
    (x : X ⟶ X⟦m⟧) (Y : C) (n : ℤ) :
    unitShiftedHomAction G .int e x (Y⟦n⟧) =
      (unitShiftedHomAction G .int e x Y)⟦n⟧' ≫ (shiftComm Y m n).hom := by
  have h := unitShiftedHomAction_shift G .int e x Y n
  have hε : (CommShift₂Setup.int (D := C)).ε m n = 1 := by
    rw [CommShift₂Setup.int_ε]
    exact (hm.mul_right n).neg_one_zpow
  rw [hε] at h
  rw [← h]
  simp

end CategoryTheory.Functor
