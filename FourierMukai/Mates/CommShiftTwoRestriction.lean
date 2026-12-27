/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Shift.CommShift
public import Mathlib.CategoryTheory.Center.NegOnePow
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import StacksFrontier.CategoryTheory.Shift.DetectingCommShift

/-!
# Bifunctors commuting with the shifts, along a fully faithful functor

Let `ι : C ⥤ D` be a fully faithful additive functor between preadditive categories with shifts by
`ℤ`, commuting with the shifts.  A bifunctor `G : C ⥤ C ⥤ C` whose composite with `ι` is
isomorphic to a bifunctor `H : C ⥤ C ⥤ D` commuting with the shifts in both variables
(`Functor.CommShift₂Int`, with the sign `(-1) ^ (p * q)`) commutes with the shifts in both
variables, with the same sign (`Functor.CommShift₂.ofPostcompInt`).

This is how a `Δ`-functor of two variables restricts to a full triangulated subcategory closed
under it (Lipman, *Notes on derived functors and Grothendieck duality*, (2.4.3)); it is used for
`⊗^L` on `D_qc(X)` (`tensorQcCommShift₂`, `FourierMukai/Mates/Monoidal/Defs.lean`).

## Main definitions

* `FourierMukai.Mates.Functor.CommShift₂.ofPostcompInt`: the structure on `G`; the shift structures
  of `G.obj X` and `G.flip.obj Y` are those transported along `e` (`Functor.CommShift.ofComp`).

## Main results

* `FourierMukai.Mates.Functor.CommShift₂.comm_ofPostcomp`: these shift structures commute up to the
  sign `(-1) ^ (m * n)`.

## References

* [Lip09, (2.4.3)]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Category

namespace FourierMukai.Mates.Functor.CommShift₂

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  {ι : C ⥤ D} [ι.Full] [ι.Faithful] [ι.Additive] [ι.CommShift ℤ]
  {G : C ⥤ C ⥤ C} {H : C ⥤ C ⥤ D} [H.CommShift₂Int]
  (e : G ⋙ (whiskeringRight C C D).obj ι ≅ H)

/-- The component `G.obj X ⋙ ι ≅ H.obj X` of `e`.  An abbreviation that fixes this type, in which
`Functor.CommShift.ofComp` takes it. -/
abbrev postcompObjIso (X : C) : G.obj X ⋙ ι ≅ H.obj X := e.app X

/-- The isomorphism `G.flip.obj Y ⋙ ι ≅ H.flip.obj Y` given by the components of `e`. -/
@[simps!]
def postcompFlipIso (Y : C) : G.flip.obj Y ⋙ ι ≅ H.flip.obj Y :=
  NatIso.ofComponents (fun X ↦ (e.app X).app Y) fun f ↦ congr_app (e.hom.naturality f) Y

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- The naturality of the commutation of two shifts, followed by a morphism: Mathlib's
`CategoryTheory.shiftComm_hom_comp_assoc`, in terms of `CategoryTheory.shiftFunctorComm`. -/
private lemma shift_map_shiftFunctorComm_hom_app_assoc {A B T : D} (f : A ⟶ B) (n m : ℤ)
    (g : (B⟦m⟧)⟦n⟧ ⟶ T) :
    (f⟦n⟧')⟦m⟧' ≫ (shiftFunctorComm D n m).hom.app B ≫ g =
      (shiftFunctorComm D n m).hom.app A ≫ (f⟦m⟧')⟦n⟧' ≫ g :=
  (shiftComm_hom_comp_assoc f n m g).symm

/-- **The sign condition reflects along a fully faithful functor**: for `e : G ⋙ ι ≅ H` with `H` a
`Functor.CommShift₂Int` bifunctor, the commutation isomorphisms of `G.obj X` and `G.flip.obj Y`
transported along `e` (`Functor.CommShift.ofComp`) commute up to the sign `(-1) ^ (m * n)`. -/
theorem comm_ofPostcomp (X Y : C) (m n : ℤ) :
    letI (X : C) := CommShift.ofComp (postcompObjIso e X) ℤ
    letI (Y : C) := CommShift.ofComp (postcompFlipIso e Y) ℤ
    ((G.obj (X⟦m⟧)).commShiftIso n).hom.app Y ≫ (((G.flip.obj Y).commShiftIso m).hom.app X)⟦n⟧' =
      ((G.flip.obj (Y⟦n⟧)).commShiftIso m).hom.app X ≫
        (((G.obj X).commShiftIso n).hom.app Y)⟦m⟧' ≫
          (shiftComm ((G.obj X).obj Y) m n).inv ≫
            ((CommShift₂Setup.int (D := C)).ε m n).val.app _ := by
  let (X : C) := CommShift.ofComp (postcompObjIso e X) ℤ
  let (Y : C) := CommShift.ofComp (postcompFlipIso e Y) ℤ
  apply ι.map_injective
  have h := H.commShift₂_comm .int X Y m n
  have h₁ (Z W : C) (k : ℤ) : ι.map (((G.obj Z).commShiftIso k).hom.app W) = _ :=
    CommShift.OfComp.map_iso_hom_app (postcompObjIso e Z) k W
  have h₂ (Z W : C) (k : ℤ) : ι.map (((G.flip.obj W).commShiftIso k).hom.app Z) = _ :=
    CommShift.OfComp.map_iso_hom_app (postcompFlipIso e W) k Z
  have hI (F : D ⥤ D) (Z W : C) {T : D} (g : F.obj ((H.obj Z).obj W) ⟶ T) :
      F.map ((e.inv.app Z).app W) ≫ F.map ((e.hom.app Z).app W) ≫ g = g := by
    rw [← F.map_comp_assoc, Iso.inv_hom_id_app_app, F.map_id, Category.id_comp]
  have hι (F : D ⥤ D) (k : ℤ) (Z : C) {T : D} (g : F.obj ((ι.obj Z)⟦k⟧) ⟶ T) :
      F.map ((ι.commShiftIso k).inv.app Z) ≫ F.map ((ι.commShiftIso k).hom.app Z) ≫ g = g := by
    rw [← F.map_comp_assoc, Iso.inv_hom_id_app, F.map_id, Category.id_comp]
  rw [shiftComm_inv_eq] at h ⊢
  simp only [CategoryTheory.Functor.map_comp, ι.map_shiftFunctorComm_hom_app, h₁, h₂,
    ι.map_shift_map, postcompObjIso, postcompFlipIso_hom_app, postcompFlipIso_inv_app,
    CatCenter.app_neg_one_zpow, CommShift₂Setup.int_ε, Units.smul_def, Category.assoc,
    CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id, Iso.app_hom, Iso.app_inv,
    CategoryTheory.Functor.comp_obj, Iso.inv_hom_id_app_assoc,
    CategoryTheory.Functor.flip_obj_obj] at h ⊢
  simp only [hI, hι, reassoc_of% h, shift_map_shiftFunctorComm_hom_app_assoc,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.id_comp, Category.comp_id]

/-- **A bifunctor whose composite with a fully faithful shift-compatible functor commutes with
the shifts in both variables does so itself**: for `e : G ⋙ ι ≅ H` with `H` a
`Functor.CommShift₂Int` bifunctor, the shift structures of `G.obj X` and `G.flip.obj Y` are those
transported along `e` (`Functor.CommShift.ofComp`), and the sign condition of `H` reflects
to `G`. -/
@[instance_reducible]
def ofPostcompInt : G.CommShift₂Int where
  commShiftObj X := CommShift.ofComp (postcompObjIso e X) ℤ
  commShift_map {X X'} f := by
    let := CommShift.ofComp (postcompObjIso e X) ℤ
    let := CommShift.ofComp (postcompObjIso e X') ℤ
    have := CommShift.ofComp_compatibility (postcompObjIso e X) ℤ
    have := CommShift.ofComp_compatibility (postcompObjIso e X') ℤ
    refine NatTrans.commShift_of_whiskerRight _ ι
      (NatTrans.commShift_of_eq_conj (postcompObjIso e X) (postcompObjIso e X') (H.map f) ?_)
    ext Y
    simp
  commShiftFlipObj Y := CommShift.ofComp (postcompFlipIso e Y) ℤ
  commShift_flip_map {Y Y'} g := by
    let := CommShift.ofComp (postcompFlipIso e Y) ℤ
    let := CommShift.ofComp (postcompFlipIso e Y') ℤ
    have := CommShift.ofComp_compatibility (postcompFlipIso e Y) ℤ
    have := CommShift.ofComp_compatibility (postcompFlipIso e Y') ℤ
    refine NatTrans.commShift_of_whiskerRight _ ι
      (NatTrans.commShift_of_eq_conj (postcompFlipIso e Y) (postcompFlipIso e Y') (H.flip.map g) ?_)
    ext X
    simp
  comm := comm_ofPostcomp e

end FourierMukai.Mates.Functor.CommShift₂
