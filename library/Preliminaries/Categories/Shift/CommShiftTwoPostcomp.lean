/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Shift/CommShiftTwoPostcomp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Shift.CommShiftTwo

/-!
# Postcomposing a bifunctor that commutes with the shifts

If `G : C₁ ⥤ C₂ ⥤ D` commutes with the shifts in both variables, in the sense of
`CategoryTheory.Functor.CommShift₂`, and `H : D ⥤ D'` commutes with the shift, then
`(X₁, X₂) ↦ H((G X₁) X₂)` commutes with the shifts in both variables. -/

@[expose] public section

namespace CategoryTheory

open Category

variable {C₁ C₂ D D' : Type*} [Category* C₁] [Category* C₂] [Category* D] [Category* D']

namespace Functor

/-! ### A `CommShift` structure is compatible with `shiftComm` -/

section ShiftComm

variable {M : Type*} [AddCommMonoid M] [HasShift D M] [HasShift D' M]

/-- `CategoryTheory.shiftComm` in terms of the isomorphisms `shiftFunctorAdd'` for the two orders of
the sum. -/
private theorem shiftComm_hom_eq {W : Type*} [Category W] [HasShift W M] (X : W) (m n : M) :
    (shiftComm X m n).hom =
      (shiftFunctorAdd' W m n (m + n) rfl).inv.app X ≫
        (shiftFunctorAdd' W n m (m + n) (add_comm n m)).hom.app X := by
  rw [show shiftComm X m n = (shiftFunctorComm W m n).app X from rfl,
    shiftFunctorComm_eq W m n (m + n) rfl]
  rfl

/-- A functor that commutes with the shift by a commutative monoid is compatible with the
isomorphism `CategoryTheory.shiftComm`, which exchanges two shifts. -/
theorem map_shiftComm_hom (H : D ⥤ D') [H.CommShift M] (Z : D) (m n : M) :
    H.map (shiftComm Z m n).hom ≫ (H.commShiftIso m).hom.app (Z⟦n⟧) ≫
          ((H.commShiftIso n).hom.app Z)⟦m⟧' =
      (H.commShiftIso n).hom.app (Z⟦m⟧) ≫ ((H.commShiftIso m).hom.app Z)⟦n⟧' ≫
        (shiftComm (H.obj Z) m n).hom := by
  have hu : ∀ (p q : M) (hpq : p + q = m + n),
      (H.commShiftIso (m + n)).hom.app Z =
        H.map ((shiftFunctorAdd' D p q (m + n) hpq).hom.app Z) ≫
          (H.commShiftIso q).hom.app (Z⟦p⟧) ≫
            ((H.commShiftIso p).hom.app Z)⟦q⟧' ≫
              (shiftFunctorAdd' D' p q (m + n) hpq).inv.app (H.obj Z) := by
    intro p q hpq
    rw [H.commShiftIso_add' hpq, CommShift.isoAdd'_hom_app]
  have e₁ := hu m n rfl
  have e₂ := hu n m (add_comm n m)
  have h₂ : H.map ((shiftFunctorAdd' D n m (m + n) (add_comm n m)).hom.app Z) ≫
        (H.commShiftIso m).hom.app (Z⟦n⟧) ≫ ((H.commShiftIso n).hom.app Z)⟦m⟧' =
      (H.commShiftIso (m + n)).hom.app Z ≫
        (shiftFunctorAdd' D' n m (m + n) (add_comm n m)).hom.app (H.obj Z) := by
    rw [e₂]
    simp
  rw [shiftComm_hom_eq, shiftComm_hom_eq, H.map_comp, assoc, h₂, e₁]
  simp only [← assoc, ← H.map_comp, Iso.inv_hom_id_app]
  simp

/-- `map_shiftComm_hom` for the inverse isomorphisms. -/
@[reassoc]
theorem map_shiftComm_inv (H : D ⥤ D') [H.CommShift M] (Z : D) (m n : M) :
    H.map (shiftComm Z m n).inv ≫ (H.commShiftIso n).hom.app (Z⟦m⟧) ≫
          ((H.commShiftIso m).hom.app Z)⟦n⟧' =
      (H.commShiftIso m).hom.app (Z⟦n⟧) ≫ ((H.commShiftIso n).hom.app Z)⟦m⟧' ≫
        (shiftComm (H.obj Z) m n).inv := by
  rw [← Iso.symm_hom, ← Iso.symm_hom (shiftComm (H.obj Z) m n), shiftComm_symm, shiftComm_symm]
  exact H.map_shiftComm_hom Z n m

end ShiftComm

/-! ### Postcomposition of a bifunctor -/

section Postcomp

variable {M : Type*} [AddCommMonoid M] [HasShift C₁ M] [HasShift C₂ M] [HasShift D M]
  [HasShift D' M]

/-- If `G` commutes with the shifts in both variables and `H` commutes with the shift, and `H`
carries the signs of the one `CategoryTheory.CommShift₂Setup` to those of the other, then `G`
followed by `H` commutes with the shifts in both variables. -/
@[instance_reducible]
def CommShift₂.postcomp (G : C₁ ⥤ C₂ ⥤ D) (H : D ⥤ D') [H.CommShift M]
    (h : CommShift₂Setup D M) (h' : CommShift₂Setup D' M) [G.CommShift₂ h]
    (hε : ∀ (m n : M) (Z : D),
      H.map ((h.ε m n).val.app Z) = (h'.ε m n).val.app (H.obj Z)) :
    (G ⋙ (whiskeringRight C₂ D D').obj H).CommShift₂ h' where
  commShiftObj X₁ := CommShift.comp (G.obj X₁) H
  commShift_map f := inferInstanceAs (NatTrans.CommShift (whiskerRight (G.map f) H) M)
  commShiftFlipObj X₂ := CommShift.comp (G.flip.obj X₂) H
  commShift_flip_map g :=
    inferInstanceAs (NatTrans.CommShift (whiskerRight (G.flip.map g) H) M)
  comm X₁ X₂ m n := by
    -- Spell the three functors as honest composites, so that
    -- `Functor.commShiftIso_comp_hom_app` applies.  The `CommShift` instances agree with the
    -- fields above on the nose.
    change ((G.obj (X₁⟦m⟧) ⋙ H).commShiftIso n).hom.app X₂ ≫
        (((G.flip.obj X₂ ⋙ H).commShiftIso m).hom.app X₁)⟦n⟧' =
      ((G.flip.obj (X₂⟦n⟧) ⋙ H).commShiftIso m).hom.app X₁ ≫
        (((G.obj X₁ ⋙ H).commShiftIso n).hom.app X₂)⟦m⟧' ≫
          (shiftComm (H.obj ((G.obj X₁).obj X₂)) m n).inv ≫
            (h'.ε m n).val.app ((H.obj ((G.obj X₁).obj X₂))⟦m⟧⟦n⟧)
    have hcen : ∀ {W W' : D'} (u : W ⟶ W'),
        (h'.ε m n).val.app W ≫ u = u ≫ (h'.ε m n).val.app W' :=
      fun u ↦ ((h'.ε m n).val.naturality u).symm
    simp only [commShiftIso_comp_hom_app, map_comp, assoc]
    rw [← commShiftIso_hom_naturality_assoc, ← commShiftIso_hom_naturality_assoc,
      ← H.map_comp_assoc, G.commShift₂_comm h X₁ X₂ m n]
    simp only [map_comp, assoc, hε m n (((G.obj X₁).obj X₂)⟦m⟧⟦n⟧), hcen,
      flip_obj_obj, comp_obj]
    rw [H.map_shiftComm_inv_assoc ((G.obj X₁).obj X₂) m n]

/-- If `G` commutes with the shifts by `ℤ` in both variables and the additive functor `H` commutes
with the shift, then `G` followed by `H` commutes with the shifts by `ℤ` in both variables. -/
noncomputable instance CommShift₂.postcompInt [Preadditive D] [Preadditive D']
    [HasShift C₁ ℤ] [HasShift C₂ ℤ]
    [HasShift D ℤ] [HasShift D' ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive]
    [∀ (n : ℤ), (shiftFunctor D' n).Additive] (G : C₁ ⥤ C₂ ⥤ D) (H : D ⥤ D') [H.CommShift ℤ]
    [H.Additive] [G.CommShift₂Int] :
    (G ⋙ (whiskeringRight C₂ D D').obj H).CommShift₂Int :=
  CommShift₂.postcomp G H CommShift₂Setup.int CommShift₂Setup.int fun m n Z ↦ by
    simp only [CommShift₂Setup.int_ε, CatCenter.app_neg_one_zpow, Units.smul_def,
      H.map_zsmul, map_id]

end Postcomp

end Functor

end CategoryTheory
