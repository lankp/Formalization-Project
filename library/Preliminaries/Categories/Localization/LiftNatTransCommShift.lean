/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Localization/LiftNatTransCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Lifting a transformation along a localization, compatibly with the shift

Let `L : C ⥤ D` be a localization functor and `F, G : D ⥤ E` functors. If a transformation
`L ⋙ F ⟶ L ⋙ G` commutes with the shift, so does the transformation `F ⟶ G` that it induces. -/

@[expose] public noncomputable section

open CategoryTheory

universe u₁ u₂ u₃ v₁ v₂ v₃

/-- The restriction along the quotient functor of a lifted transformation is the original one. -/
theorem CategoryTheory.whiskerLeft_natTransLift {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {r : HomRel C} {F G : CategoryTheory.Quotient r ⥤ D}
    (τ : CategoryTheory.Quotient.functor r ⋙ F ⟶ CategoryTheory.Quotient.functor r ⋙ G) :
    Functor.whiskerLeft (CategoryTheory.Quotient.functor r)
      (CategoryTheory.Quotient.natTransLift r τ) = τ := by
  ext X
  rfl

/-- If a transformation `L ⋙ F ⟶ L ⋙ G` commutes with the shift, so does the transformation `F ⟶ G`
that it induces along the localization `L`. -/
theorem CategoryTheory.Localization.liftNatTrans_compLeft_commShift
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {E : Type u₃}
    [Category.{v₃} E] (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] (F G : D ⥤ E)
    (M : Type*) [AddMonoid M] [HasShift C M] [HasShift D M] [HasShift E M]
    [L.CommShift M] [F.CommShift M] [G.CommShift M] (τ : L ⋙ F ⟶ L ⋙ G)
    [NatTrans.CommShift τ M] :
    NatTrans.CommShift (Localization.liftNatTrans L W (L ⋙ F) (L ⋙ G) F G τ) M := by
  refine ⟨fun a ↦ Localization.natTrans_ext L W fun X ↦ ?_⟩
  have hσ : ∀ Y, (Localization.liftNatTrans L W (L ⋙ F) (L ⋙ G) F G τ).app (L.obj Y) =
      τ.app Y := fun Y ↦ by simp
  have hnat := (Localization.liftNatTrans L W (L ⋙ F) (L ⋙ G) F G τ).naturality
    ((L.commShiftIso a).hom.app X)
  dsimp only [Functor.comp_obj] at hnat
  have hL : F.map ((L.commShiftIso a).hom.app X) ≫
        (F.commShiftIso a).hom.app (L.obj X) ≫
          (CategoryTheory.shiftFunctor E a).map (τ.app X) =
      τ.app ((CategoryTheory.shiftFunctor C a).obj X) ≫
        G.map ((L.commShiftIso a).hom.app X) ≫
          (G.commShiftIso a).hom.app (L.obj X) := by
    rw [← Category.assoc, ← Functor.commShiftIso_comp_hom_app, NatTrans.shift_app_comm,
      Functor.commShiftIso_comp_hom_app]
  have hR : F.map ((L.commShiftIso a).hom.app X) ≫
        (Localization.liftNatTrans L W (L ⋙ F) (L ⋙ G) F G τ).app
            ((CategoryTheory.shiftFunctor D a).obj (L.obj X)) ≫
          (G.commShiftIso a).hom.app (L.obj X) =
      τ.app ((CategoryTheory.shiftFunctor C a).obj X) ≫
        G.map ((L.commShiftIso a).hom.app X) ≫
          (G.commShiftIso a).hom.app (L.obj X) := by
    rw [← Category.assoc, hnat, hσ ((CategoryTheory.shiftFunctor C a).obj X), Category.assoc]
  dsimp
  rw [hσ, ← cancel_epi (F.map ((L.commShiftIso a).hom.app X))]
  exact hL.trans hR.symm

end
