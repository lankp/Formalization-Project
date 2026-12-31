/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# The direct sum of two adjunctions

If `F₁ ⊣ G₁` and `F₂ ⊣ G₂` are adjunctions of additive functors between preadditive categories,
the direct sum `F` of `F₁` and `F₂` is left adjoint to the direct sum `G` of `G₁` and `G₂`. The unit
`X ⟶ G F X` is the sum of the units of the two adjunctions, followed by the inclusions of `G₁ F₁ X`
and `G₂ F₂ X`.

The direct sums are given as binary bicones in the categories of functors.

## Main definitions

* `CategoryTheory.Adjunction.biprod`: the adjunction.

## Main results

* `CategoryTheory.NatTrans.CommShift.instAdd`: sums of natural transformations that commute with
  shifts commute with shifts.
* `CategoryTheory.NatTrans.CommShift.snd_of_isBilimit`: a projection of a direct sum of functors
  commutes with shifts if the inclusions do.
* `CategoryTheory.Adjunction.commShift_biprod`: the direct sum of two adjunctions that commute with
  shifts commutes with shifts.
* `CategoryTheory.Adjunction.rightAdjointObjIsoBiprod`: the value of a right adjoint of a direct sum
  of two left adjoints.
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]

namespace NatTrans.CommShift

variable {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A]
  [∀ a : A, (shiftFunctor D a).Additive] {F G : C ⥤ D} [F.CommShift A] [G.CommShift A]

instance instAdd (α β : F ⟶ G) [NatTrans.CommShift α A] [NatTrans.CommShift β A] :
    NatTrans.CommShift (α + β) A where
  shift_comm a := by
    ext X
    simp [NatTrans.shift_app_comm α a X, NatTrans.shift_app_comm β a X, Functor.map_add]

/-- The second projection of a direct sum of functors commutes with the shifts if the two inclusions
do. -/
theorem snd_of_isBilimit {F₁ F₂ : C ⥤ D} {b : BinaryBicone F₁ F₂} (hb : b.IsBilimit)
    [F₁.CommShift A] [F₂.CommShift A] [b.pt.CommShift A] [NatTrans.CommShift b.inl A]
    [NatTrans.CommShift b.inr A] : NatTrans.CommShift b.snd A where
  shift_comm a := by
    ext X
    have h₁ (Y : C) : b.inl.app Y ≫ b.snd.app Y = 0 := congr_app b.inl_snd Y
    have h₂ (Y : C) : b.inr.app Y ≫ b.snd.app Y = 𝟙 _ := congr_app b.inr_snd Y
    have h : b.fst.app (X⟦a⟧) ≫ b.inl.app (X⟦a⟧) + b.snd.app (X⟦a⟧) ≫ b.inr.app (X⟦a⟧) = 𝟙 _ :=
      congr_app (IsBilimit.binary_total hb) (X⟦a⟧)
    have e₁ : b.inl.app (X⟦a⟧) ≫ (b.pt.commShiftIso a).hom.app X ≫ (b.snd.app X)⟦a⟧' = 0 := by
      rw [← NatTrans.shift_app_comm_assoc b.inl a X, ← Functor.map_comp, h₁, Functor.map_zero,
        comp_zero]
    have e₂ : b.inr.app (X⟦a⟧) ≫ (b.pt.commShiftIso a).hom.app X ≫ (b.snd.app X)⟦a⟧' =
        (F₂.commShiftIso a).hom.app X := by
      rw [← NatTrans.shift_app_comm_assoc b.inr a X, ← Functor.map_comp, h₂, Functor.map_id]
      exact Category.comp_id _
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    rw [← Category.id_comp ((b.pt.commShiftIso a).hom.app X), Category.assoc]
    refine (congr_arg (· ≫ _) h.symm).trans ?_
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, e₁, e₂, comp_zero, zero_add]

end NatTrans.CommShift

/-- A direct sum of additive functors is additive. -/
theorem Limits.BinaryBicone.IsBilimit.additive_pt [Preadditive C] {F₁ F₂ : C ⥤ D}
    {b : BinaryBicone F₁ F₂} (hb : b.IsBilimit) [F₁.Additive] [F₂.Additive] : b.pt.Additive := by
  have h {X Y : C} (f : X ⟶ Y) : b.pt.map f =
      b.fst.app X ≫ F₁.map f ≫ b.inl.app Y + b.snd.app X ≫ F₂.map f ≫ b.inr.app Y := by
    rw [b.inl.naturality, b.inr.naturality, ← Category.assoc, ← Category.assoc,
      ← Preadditive.add_comp]
    exact (Category.id_comp _).symm.trans
      (congr_arg (· ≫ b.pt.map f) (congr_app (IsBilimit.binary_total hb) X).symm)
  refine ⟨fun {X Y f g} ↦ ?_⟩
  simp only [h, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
  abel

namespace Adjunction

variable [Preadditive C] {F₁ F₂ : C ⥤ D} {G₁ G₂ : D ⥤ C} (bF : BinaryBicone F₁ F₂)
  (bG : BinaryBicone G₁ G₂)

/-- The unit of the direct sum of two adjunctions. -/
def biprodUnit (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) : 𝟭 C ⟶ bF.pt ⋙ bG.pt :=
  adj₁.unit ≫ Functor.whiskerRight bF.inl G₁ ≫ Functor.whiskerLeft bF.pt bG.inl +
    adj₂.unit ≫ Functor.whiskerRight bF.inr G₂ ≫ Functor.whiskerLeft bF.pt bG.inr

/-- The counit of the direct sum of two adjunctions. -/
def biprodCounit (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) : bG.pt ⋙ bF.pt ⟶ 𝟭 D :=
  Functor.whiskerLeft bG.pt bF.fst ≫ Functor.whiskerRight bG.fst F₁ ≫ adj₁.counit +
    Functor.whiskerLeft bG.pt bF.snd ≫ Functor.whiskerRight bG.snd F₂ ≫ adj₂.counit

/-- The unit of the direct sum of two adjunctions `F₁ ⊣ G₁` and `F₂ ⊣ G₂` at `X`: the sum over `i`
of the unit `X ⟶ Gᵢ (Fᵢ X)` followed by the inclusions of `Fᵢ` in the sum of `F₁` and `F₂` and of
`Gᵢ` in the sum of `G₁` and `G₂`. -/
theorem biprodUnit_app (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (X : C) :
    (biprodUnit bF bG adj₁ adj₂).app X =
      adj₁.unit.app X ≫ G₁.map (bF.inl.app X) ≫ bG.inl.app (bF.pt.obj X) +
        adj₂.unit.app X ≫ G₂.map (bF.inr.app X) ≫ bG.inr.app (bF.pt.obj X) :=
  rfl

/-- The counit of the direct sum of two adjunctions `F₁ ⊣ G₁` and `F₂ ⊣ G₂` at `Y`: the sum over `i`
of the projections onto `Fᵢ` and onto `Gᵢ` followed by the counit `Fᵢ (Gᵢ Y) ⟶ Y`. -/
theorem biprodCounit_app (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (Y : D) :
    (biprodCounit bF bG adj₁ adj₂).app Y =
      bF.fst.app (bG.pt.obj Y) ≫ F₁.map (bG.fst.app Y) ≫ adj₁.counit.app Y +
        bF.snd.app (bG.pt.obj Y) ≫ F₂.map (bG.snd.app Y) ≫ adj₂.counit.app Y :=
  rfl

variable {bF bG}

private theorem map_unit_comp_fst [F₁.Additive] (adj₁ : F₁ ⊣ G₁)
    (adj₂ : F₂ ⊣ G₂) (X : C) :
    bF.pt.map ((biprodUnit bF bG adj₁ adj₂).app X) ≫ bF.fst.app _ ≫
      F₁.map (bG.fst.app _) ≫ adj₁.counit.app _ = bF.fst.app X ≫ bF.inl.app X := by
  have h₁ (Y : D) : F₁.map (bG.inl.app Y) ≫ F₁.map (bG.fst.app Y) = 𝟙 _ := by
    rw [← F₁.map_comp, ← NatTrans.comp_app, bG.inl_fst, NatTrans.id_app, F₁.map_id]
  have h₂ (Y : D) : F₁.map (bG.inr.app Y) ≫ F₁.map (bG.fst.app Y) = 0 := by
    rw [← F₁.map_comp, ← NatTrans.comp_app, bG.inr_fst, NatTrans.app_zero, F₁.map_zero]
  rw [bF.fst.naturality_assoc, ← F₁.map_comp_assoc]
  simp [biprodUnit, Preadditive.add_comp, reassoc_of% h₁, reassoc_of% h₂]

private theorem map_unit_comp_snd [F₂.Additive] (adj₁ : F₁ ⊣ G₁)
    (adj₂ : F₂ ⊣ G₂) (X : C) :
    bF.pt.map ((biprodUnit bF bG adj₁ adj₂).app X) ≫ bF.snd.app _ ≫
      F₂.map (bG.snd.app _) ≫ adj₂.counit.app _ = bF.snd.app X ≫ bF.inr.app X := by
  have h₁ (Y : D) : F₂.map (bG.inl.app Y) ≫ F₂.map (bG.snd.app Y) = 0 := by
    rw [← F₂.map_comp, ← NatTrans.comp_app, bG.inl_snd, NatTrans.app_zero, F₂.map_zero]
  have h₂ (Y : D) : F₂.map (bG.inr.app Y) ≫ F₂.map (bG.snd.app Y) = 𝟙 _ := by
    rw [← F₂.map_comp, ← NatTrans.comp_app, bG.inr_snd, NatTrans.id_app, F₂.map_id]
  rw [bF.snd.naturality_assoc, ← F₂.map_comp_assoc]
  simp [biprodUnit, Preadditive.add_comp, reassoc_of% h₁, reassoc_of% h₂]

private theorem inl_unit_comp_map (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (Y : D) :
    (adj₁.unit.app _ ≫ G₁.map (bF.inl.app _) ≫ bG.inl.app _) ≫
      bG.pt.map ((biprodCounit bF bG adj₁ adj₂).app Y) = bG.fst.app Y ≫ bG.inl.app Y := by
  have h₁ (X : C) : bF.inl.app X ≫ bF.fst.app X = 𝟙 _ := congr_app bF.inl_fst X
  have h₂ (X : C) : bF.inl.app X ≫ bF.snd.app X = 0 := congr_app bF.inl_snd X
  rw [Category.assoc, Category.assoc, ← bG.inl.naturality, ← G₁.map_comp_assoc]
  have h : bF.inl.app _ ≫ (biprodCounit bF bG adj₁ adj₂).app Y =
      F₁.map (bG.fst.app Y) ≫ adj₁.counit.app Y := by
    simp [biprodCounit, Preadditive.comp_add, reassoc_of% h₁, reassoc_of% h₂]
  rw [h, G₁.map_comp, Category.assoc]
  exact (adj₁.unit_naturality_assoc (bG.fst.app Y) _).trans
    (congr_arg _ (adj₁.right_triangle_components_assoc Y _))

private theorem inr_unit_comp_map (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (Y : D) :
    (adj₂.unit.app _ ≫ G₂.map (bF.inr.app _) ≫ bG.inr.app _) ≫
      bG.pt.map ((biprodCounit bF bG adj₁ adj₂).app Y) = bG.snd.app Y ≫ bG.inr.app Y := by
  have h₁ (X : C) : bF.inr.app X ≫ bF.fst.app X = 0 := congr_app bF.inr_fst X
  have h₂ (X : C) : bF.inr.app X ≫ bF.snd.app X = 𝟙 _ := congr_app bF.inr_snd X
  rw [Category.assoc, Category.assoc, ← bG.inr.naturality, ← G₂.map_comp_assoc]
  have h : bF.inr.app _ ≫ (biprodCounit bF bG adj₁ adj₂).app Y =
      F₂.map (bG.snd.app Y) ≫ adj₂.counit.app Y := by
    simp [biprodCounit, Preadditive.comp_add, reassoc_of% h₁, reassoc_of% h₂]
  rw [h, G₂.map_comp, Category.assoc]
  exact (adj₂.unit_naturality_assoc (bG.snd.app Y) _).trans
    (congr_arg _ (adj₂.right_triangle_components_assoc Y _))

/-- **The direct sum of two adjunctions**: the direct sum of `F₁` and `F₂` is left adjoint to the
direct sum of `G₁` and `G₂`, if `F₁ ⊣ G₁` and `F₂ ⊣ G₂`. -/
@[simps! unit counit]
def biprod (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (hF : bF.IsBilimit) (hG : bG.IsBilimit)
    [F₁.Additive] [F₂.Additive] : bF.pt ⊣ bG.pt :=
  Adjunction.mkOfUnitCounit
    { unit := biprodUnit bF bG adj₁ adj₂
      counit := biprodCounit bF bG adj₁ adj₂
      left_triangle := by
        ext X
        have h := congr_app (IsBilimit.binary_total hF) X
        have h₁ := map_unit_comp_fst (bF := bF) (bG := bG) adj₁ adj₂ X
        have h₂ := map_unit_comp_snd (bF := bF) (bG := bG) adj₁ adj₂ X
        simp only [NatTrans.app_add, NatTrans.comp_app] at h
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
          Functor.whiskerLeft_app, Category.id_comp]
        refine Eq.trans ?_ h
        rw [← h₁, ← h₂, ← Preadditive.comp_add]
        exact congr_arg _ (biprodCounit_app bF bG adj₁ adj₂ _)
      right_triangle := by
        have : G₁.Additive := adj₁.right_adjoint_additive
        have : G₂.Additive := adj₂.right_adjoint_additive
        ext Y
        have h := congr_app (IsBilimit.binary_total hG) Y
        have h₁ := inl_unit_comp_map (bF := bF) (bG := bG) adj₁ adj₂ Y
        have h₂ := inr_unit_comp_map (bF := bF) (bG := bG) adj₁ adj₂ Y
        simp only [NatTrans.app_add, NatTrans.comp_app] at h
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_inv_app,
          Functor.whiskerLeft_app, Category.id_comp]
        refine Eq.trans ?_ h
        rw [← h₁, ← h₂, ← Preadditive.add_comp]
        exact congr_arg (· ≫ _) (biprodUnit_app bF bG adj₁ adj₂ _) }

/-- **The direct sum of two adjunctions that commute with the shifts commutes with the shifts**, if
the inclusions of the two direct sums do. -/
theorem commShift_biprod {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A]
    [∀ a : A, (shiftFunctor C a).Additive] [F₁.CommShift A] [F₂.CommShift A] [G₁.CommShift A]
    [G₂.CommShift A] [bF.pt.CommShift A] [bG.pt.CommShift A] (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂)
    (hF : bF.IsBilimit) (hG : bG.IsBilimit) [F₁.Additive] [F₂.Additive] [adj₁.CommShift A]
    [adj₂.CommShift A] [NatTrans.CommShift bF.inl A] [NatTrans.CommShift bF.inr A]
    [NatTrans.CommShift bG.inl A] [NatTrans.CommShift bG.inr A] :
    (biprod adj₁ adj₂ hF hG).CommShift A :=
  have : NatTrans.CommShift (biprodUnit bF bG adj₁ adj₂) A := by
    unfold biprodUnit
    infer_instance
  Adjunction.CommShift.mk' _ A this

/-- **The value of a right adjoint of a direct sum**: if `F₁ ⊣ G₁`, `F₂ ⊣ G₂` and `G` is right
adjoint to the direct sum of `F₁` and `F₂`, then `G Y ≅ G₁ Y ⊞ G₂ Y`. -/
noncomputable def rightAdjointObjIsoBiprod [HasBinaryBiproducts C] (adj₁ : F₁ ⊣ G₁)
    (adj₂ : F₂ ⊣ G₂) (hF : bF.IsBilimit) [F₁.Additive] [F₂.Additive] {G : D ⥤ C} (adj : bF.pt ⊣ G)
    (Y : D) : G.obj Y ≅ G₁.obj Y ⊞ G₂.obj Y :=
  (adj.rightAdjointUniq (biprod adj₁ adj₂ hF (pointwiseBinaryBicone.isBilimit G₁ G₂))).app Y

end Adjunction

end CategoryTheory
