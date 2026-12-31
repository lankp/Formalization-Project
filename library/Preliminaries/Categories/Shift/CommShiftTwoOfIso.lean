/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Shift/CommShiftTwoOfIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Shift.CommShiftTwo

/-!
# Two-variable commutation with the shift under an isomorphism of bifunctors

`CategoryTheory.Functor.CommShift₂` is transported along an isomorphism `G ≅ G'` of bifunctors, as
`CategoryTheory.Functor.CommShift.ofIso` does in one variable.
-/

@[expose] public section

namespace CategoryTheory

open Category CategoryTheory.Functor

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]

namespace Functor.CommShift₂

variable {M : Type*} [AddCommMonoid M] [HasShift C₁ M] [HasShift C₂ M] [HasShift D M]
  {G G' : C₁ ⥤ C₂ ⥤ D} (e : G ≅ G') (h : CommShift₂Setup D M) [G.CommShift₂ h]

/-- The isomorphism `G.flip ≅ G'.flip` given by `e`. -/
abbrev flipIso : G.flip ≅ G'.flip := (flipFunctor C₁ C₂ D).mapIso e

/-- The action of a functor on a morphism is conjugate to that of an isomorphic functor. -/
private theorem map_eq_conj {A B : Type*} [Category* A] [Category* B] {F F' : A ⥤ B} (ee : F ≅ F')
    {X Y : A} (f : X ⟶ Y) : F'.map f = (ee.app X).inv ≫ F.map f ≫ (ee.app Y).hom := by
  rw [Iso.app_inv, Iso.app_hom, ee.hom.naturality f, ← Category.assoc, ee.inv_hom_id_app,
    Category.id_comp]

/-- A bifunctor isomorphic to one that commutes with the shifts in both variables commutes with
them. -/
@[instance_reducible]
def ofIso : G'.CommShift₂ h where
  commShiftObj X₁ := CommShift.ofIso (e.app X₁) M
  commShiftFlipObj X₂ := CommShift.ofIso ((flipIso e).app X₂) M
  commShift_map {X₁ Y₁} f := by
    have h₁ := CommShift.ofIso_compatibility (e.app X₁) M
    have h₂ := CommShift.ofIso_compatibility (e.app Y₁) M
    rw [map_eq_conj e f]
    infer_instance
  commShift_flip_map {X₂ Y₂} g := by
    have h₁ := CommShift.ofIso_compatibility ((flipIso e).app X₂) M
    have h₂ := CommShift.ofIso_compatibility ((flipIso e).app Y₂) M
    rw [map_eq_conj (flipIso e) g]
    infer_instance
  comm X₁ X₂ m n := by
    have cancel (k : M) (Y : C₁) (Z : C₂) {W : D} (g : ((G.obj Y).obj Z)⟦k⟧ ⟶ W) :
        ((e.hom.app Y).app Z)⟦k⟧' ≫ ((e.inv.app Y).app Z)⟦k⟧' ≫ g = g := by
      rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app_app, Functor.map_id,
        Category.id_comp]
    have hsc := ((shiftFunctorComm D m n).inv.naturality ((e.hom.app X₁).app X₂)).symm
    have hε := ((h.ε m n).val.naturality
      ((shiftFunctor D n).map ((shiftFunctor D m).map ((e.hom.app X₁).app X₂)))).symm
    simp only [CommShift.ofIso_commShiftIso_hom_app, flipIso, flipFunctor_map_app_app,
      Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv, Functor.map_comp,
      Category.assoc, cancel]
    rw [G.commShift₂_comm_assoc h X₁ X₂ m n]
    simp only [Iso.app_inv, Functor.comp_map] at hsc hε ⊢
    rw [hε, reassoc_of% hsc]

/-- The isomorphism `e` is compatible with the shifts in both variables for the transported
structure. -/
theorem ofIso_commShift₂ :
    letI := ofIso e h
    NatTrans.CommShift₂ e.hom h :=
  let := ofIso e h
  { commShift_app X₁ := CommShift.ofIso_compatibility (e.app X₁) M
    commShift_flipApp X₂ := CommShift.ofIso_compatibility ((flipIso e).app X₂) M }

section Int

variable [Preadditive D] [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] {G G' : C₁ ⥤ C₂ ⥤ D} (e : G ≅ G') [G.CommShift₂Int]

/-- A bifunctor isomorphic to one that commutes with the shifts by `ℤ` in both variables, with the
sign `(-1) ^ (p * q)`, commutes with them. -/
@[instance_reducible]
noncomputable def ofIsoInt : G'.CommShift₂Int := ofIso e CommShift₂Setup.int

/-- The isomorphism `e` is compatible with the shifts by `ℤ` in both variables. -/
theorem ofIsoInt_commShift₂ :
    letI := ofIsoInt e
    NatTrans.CommShift₂Int e.hom :=
  ofIso_commShift₂ e CommShift₂Setup.int

end Int

end Functor.CommShift₂

end CategoryTheory

end
