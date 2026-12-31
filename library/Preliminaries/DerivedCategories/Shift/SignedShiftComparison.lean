/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Preliminaries.DerivedCategories.Shift.SignedShift

/-!
# Functors commuting with shifts and the shift as a triangulated functor

Let the shift functors carry the structure `CategoryTheory.shiftFunctorSignedCommShift`, with the
sign `(-1)^(m * n)`. If a functor `H` commutes with the shifts, the isomorphism `H (X⟦n⟧) ≅ (H
X)⟦n⟧` commutes with the shifts in `X`. If a bifunctor `G` commutes with the shifts in both
variables, with the usual sign, the isomorphism `G (X, Y⟦n⟧) ≅ (G (X, Y))⟦n⟧` commutes with the
shifts in `X`.

## Main definitions

* `CategoryTheory.Functor.flipObjShiftIso`: `G (-, Y⟦n⟧) ≅ G (-, Y) ⋙ shiftFunctor n`.

## Main results

* `CategoryTheory.Functor.instCommShiftCommShiftIsoHom`,
  `CategoryTheory.Functor.instCommShiftFlipObjShiftIso`: the two compatibilities.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] {D : Type u₃}
  [Category.{v₃} D] [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive]

attribute [local instance] shiftFunctorSignedCommShift

section

variable [Preadditive C₁] [∀ n : ℤ, (shiftFunctor C₁ n).Additive]

/-- **The isomorphism `H (X⟦n⟧) ≅ (H X)⟦n⟧` commutes with the shifts in `X`**, for the structure on
the shift by `n` with the sign `(-1)^(m * n)`. -/
instance instCommShiftCommShiftIsoHom (H : C₁ ⥤ D) [H.Additive] [H.CommShift ℤ] (n : ℤ) :
    NatTrans.CommShift (H.commShiftIso n).hom ℤ where
  shift_comm m := by
    ext X
    have h := map_shiftFunctorComm_hom_app H X m n
    simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, commShiftIso_comp_hom_app,
      shiftFunctorSigned_commShiftIso_hom_app, map_units_smul, Linear.units_smul_comp,
      Linear.comp_units_smul, h, Category.assoc, Iso.inv_hom_id_app_assoc]
    have e : ((H.commShiftIso n).inv.app X)⟦m⟧' ≫ ((H.commShiftIso n).hom.app X)⟦m⟧' =
        𝟙 (((H.obj X)⟦n⟧)⟦m⟧) := by
      rw [← Functor.map_comp, Iso.inv_hom_id_app]
      exact Functor.map_id _ _
    rw [e]
    exact congr_arg (fun f ↦ (m * n).negOnePow • (H.commShiftIso n).hom.app (X⟦m⟧) ≫
      ((H.commShiftIso m).hom.app X)⟦n⟧' ≫ f) (Category.comp_id _)

end

/-- For a bifunctor `G` commuting with the shifts in the second variable,
`G (X, Y⟦n⟧) ≅ (G (X, Y))⟦n⟧`, natural in `X`. -/
def flipObjShiftIso (G : C₁ ⥤ C₂ ⥤ D) [G.CommShift₂Int] (Y : C₂) (n : ℤ) :
    G.flip.obj (Y⟦n⟧) ≅ G.flip.obj Y ⋙ shiftFunctor D n :=
  NatIso.ofComponents (fun X ↦ ((G.obj X).commShiftIso n).app Y)
    fun f ↦ (NatTrans.shift_app_comm (G.map f) n Y).symm

theorem flipObjShiftIso_hom_app (G : C₁ ⥤ C₂ ⥤ D) [G.CommShift₂Int] (Y : C₂) (n : ℤ) (X : C₁) :
    (flipObjShiftIso G Y n).hom.app X = ((G.obj X).commShiftIso n).hom.app Y :=
  rfl

theorem flipObjShiftIso_inv_app (G : C₁ ⥤ C₂ ⥤ D) [G.CommShift₂Int] (Y : C₂) (n : ℤ) (X : C₁) :
    (flipObjShiftIso G Y n).inv.app X = ((G.obj X).commShiftIso n).inv.app Y :=
  rfl

/-- **The isomorphism `G (X, Y⟦n⟧) ≅ (G (X, Y))⟦n⟧` commutes with the shifts in `X`**, for the
structure on the shift by `n` with the sign `(-1)^(m * n)`. -/
instance instCommShiftFlipObjShiftIso (G : C₁ ⥤ C₂ ⥤ D) [G.CommShift₂Int] (Y : C₂) (n : ℤ) :
    NatTrans.CommShift (flipObjShiftIso G Y n).hom ℤ where
  shift_comm m := by
    ext X
    have h := G.commShift₂_comm .int X Y m n
    simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, commShiftIso_comp_hom_app,
      shiftFunctorSigned_commShiftIso_hom_app, Linear.comp_units_smul]
    simp only [CommShift₂Setup.int_ε, CatCenter.app_neg_one_zpow] at h
    have h' : (((G.obj (X⟦m⟧)).commShiftIso n).hom.app Y ≫
        (((G.flip.obj Y).commShiftIso m).hom.app X)⟦n⟧') ≫
          (shiftFunctorComm D m n).hom.app ((G.obj X).obj Y) =
        (m * n).negOnePow • ((G.flip.obj (Y⟦n⟧)).commShiftIso m).hom.app X ≫
          (((G.obj X).commShiftIso n).hom.app Y)⟦m⟧' := by
      rw [h]
      simp only [Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc, Category.id_comp]
      refine congr_arg ((m * n).negOnePow • ((G.flip.obj (Y⟦n⟧)).commShiftIso m).hom.app X ≫ ·) ?_
      refine Eq.trans ?_ (Category.comp_id _)
      exact congr_arg ((((G.obj X).commShiftIso n).hom.app Y)⟦m⟧' ≫ ·)
        ((shiftFunctorComm D m n).inv_hom_id_app ((G.obj X).obj Y))
    refine Eq.trans ?_
      (congr_arg ((m * n).negOnePow • ·) ((Category.assoc _ _ _).symm.trans h')).symm
    rw [smul_smul, Int.units_mul_self, one_smul]
    exact congrArg (fun φ ↦ _ ≫ (shiftFunctor D m).map φ) (flipObjShiftIso_hom_app G Y n X)

end CategoryTheory.Functor
