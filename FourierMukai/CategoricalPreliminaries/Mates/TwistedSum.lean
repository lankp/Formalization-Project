/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.Mates.AdjunctionUnits
public import FourierMukai.CategoricalPreliminaries.Mates.AdjunctionUnitsBicategory
public import FourierMukai.ForMathlib.CategoryTheory.Adjunction.Biprod
public import FourierMukai.ForMathlib.CategoryTheory.Shift.SignedShift

/-!
# Direct sums of adjunctions, twisted by a unipotent automorphism

Let `F₁ ⊣ G₁` and `F₂ ⊣ G₂` be adjunctions of additive functors and `θ : 𝟭 ⟶ G₁ F₂` a natural
transformation, with mate `ν : G₂ ⟶ G₁`. The direct sum of the two adjunctions, twisted by the
automorphism `(1, ν; 0, 1)` of the direct sum of `G₁` and `G₂` as in [GL26, Lemma C.1 (1)], is an
adjunction between the direct sums. The component `𝟭 ⟶ G₁ F₂` of its unit is `θ`. This is the
construction of the adjunction of [GL26, Example-Claim C.4].

## Main definitions

* `FourierMukai.CategoricalPreliminaries.Adjunction.mateOfUnit`: the mate `ν` of `θ`.
* `FourierMukai.CategoricalPreliminaries.Adjunction.unipotent`: the automorphism `(1, ν; 0, 1)`.
* `FourierMukai.CategoricalPreliminaries.Adjunction.twistedSum`: the twisted sum of the two
  adjunctions.

## Main results

* `FourierMukai.CategoricalPreliminaries.Adjunction.twistedSum_unit_comp`: the component `𝟭 ⟶ G₁ F₂`
  of the unit is `θ`.
* `FourierMukai.CategoricalPreliminaries.Adjunction.twistedSum_counit_components`: the components of
  the counit.
* `FourierMukai.CategoricalPreliminaries.Adjunction.commShift_unipotent_hom`: the automorphism
  commutes with the shifts, that is, it is a 2-morphism of the 2-category of triangulated
  categories.

## References

* [GL26] Lemma C.1 (`cmp:lem:units`), Example-Claim C.4 (`cmp:ex:unit`).
-/

@[expose] public section

namespace FourierMukai.CategoricalPreliminaries.Adjunction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Adjunction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [Preadditive C]
  [Preadditive D] {F₁ F₂ : C ⥤ D} {G₁ G₂ : D ⥤ C} {bF : BinaryBicone F₁ F₂}
  {bG : BinaryBicone G₁ G₂}

/-- The mate `G₂ ⟶ G₁` of a transformation `θ : 𝟭 ⟶ G₁ F₂`, for an adjunction `F₂ ⊣ G₂`. -/
def mateOfUnit (adj₂ : F₂ ⊣ G₂) (θ : 𝟭 C ⟶ F₂ ⋙ G₁) : G₂ ⟶ G₁ :=
  G₂.rightUnitor.inv ≫ Functor.whiskerLeft G₂ θ ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight adj₂.counit G₁ ≫ G₁.leftUnitor.hom

omit [Preadditive C] [Preadditive D] in
/-- The unit of `F₂ ⊣ G₂` followed by the mate of `θ` is `θ`. -/
theorem unit_comp_mateOfUnit (adj₂ : F₂ ⊣ G₂) (θ : 𝟭 C ⟶ F₂ ⋙ G₁) (X : C) :
    adj₂.unit.app X ≫ (mateOfUnit adj₂ θ).app (F₂.obj X) = θ.app X := by
  have h := θ.naturality (adj₂.unit.app X)
  simp only [mateOfUnit, NatTrans.comp_app, Functor.rightUnitor_inv_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    Category.id_comp, reassoc_of% h]
  have h' : G₁.map (F₂.map (adj₂.unit.app X)) ≫ G₁.map (adj₂.counit.app (F₂.obj X)) = 𝟙 _ :=
    (G₁.map_comp _ _).symm.trans
      ((congr_arg G₁.map (adj₂.left_triangle_components X)).trans (G₁.map_id _))
  exact (congr_arg (θ.app X ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congr_arg (· ≫ 𝟙 _) h').trans (Category.comp_id _)))).trans (Category.comp_id _)

omit [Preadditive C] [Preadditive D] in
/-- The mate of `θ` is `θ` followed by the counit of `F₂ ⊣ G₂`. -/
theorem mateOfUnit_app (adj₂ : F₂ ⊣ G₂) (θ : 𝟭 C ⟶ F₂ ⋙ G₁) (Y : D) :
    (mateOfUnit adj₂ θ).app Y = θ.app (G₂.obj Y) ≫ G₁.map (adj₂.counit.app Y) := by
  simp [mateOfUnit]

/-- The endomorphism of the direct sum `G` of `G₁` and `G₂` with the single nonzero entry
`ν : G₂ ⟶ G₁`. -/
def upperEntry (bG : BinaryBicone G₁ G₂) (ν : G₂ ⟶ G₁) : bG.pt ⟶ bG.pt :=
  bG.snd ≫ ν ≫ bG.inl

omit [Preadditive D] in
/-- The composite of two endomorphisms of the direct sum of `G₁` and `G₂` whose only nonzero entry
is a morphism `G₂ ⟶ G₁` is zero. -/
theorem upperEntry_comp_upperEntry (ν ν' : G₂ ⟶ G₁) :
    upperEntry bG ν ≫ upperEntry bG ν' = 0 := by
  simp [upperEntry]

/-- The automorphism of the direct sum of `G₁` and `G₂` with matrix `(1, ν; 0, 1)`. -/
@[simps]
def unipotent (bG : BinaryBicone G₁ G₂) (ν : G₂ ⟶ G₁) : bG.pt ≅ bG.pt where
  hom := 𝟙 _ + upperEntry bG ν
  inv := 𝟙 _ - upperEntry bG ν
  hom_inv_id := by simp [Preadditive.add_comp, Preadditive.comp_sub, upperEntry_comp_upperEntry]
  inv_hom_id := by simp [Preadditive.sub_comp, Preadditive.comp_add, upperEntry_comp_upperEntry]

/-- **The twisted sum of two adjunctions.** The direct sum of the adjunctions `F₁ ⊣ G₁` and
`F₂ ⊣ G₂`, twisted by the automorphism `(1, ν; 0, 1)` of the direct sum of `G₁` and `G₂`, where `ν`
is the mate of `θ : 𝟭 ⟶ G₁ F₂`. -/
def twistedSum (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (hF : bF.IsBilimit) (hG : bG.IsBilimit)
    [F₁.Additive] [F₂.Additive] (θ : 𝟭 C ⟶ F₂ ⋙ G₁) :
    bF.pt ⊣ bG.pt :=
  twist (Adjunction.biprod adj₁ adj₂ hF hG) (unipotent bG (mateOfUnit adj₂ θ))

/-- The twisted sum is the direct sum of the two adjunctions, twisted by the automorphism
`(1, ν; 0, 1)` for the mate `ν` of `θ`. -/
theorem twistedSum_eq (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (hF : bF.IsBilimit) (hG : bG.IsBilimit)
    [F₁.Additive] [F₂.Additive] (θ : 𝟭 C ⟶ F₂ ⋙ G₁) :
    twistedSum adj₁ adj₂ hF hG θ =
      twist (Adjunction.biprod adj₁ adj₂ hF hG) (unipotent bG (mateOfUnit adj₂ θ)) :=
  rfl

/-- **The component `𝟭 ⟶ G₁ F₂` of the unit of the twisted sum is `θ`.** -/
theorem twistedSum_unit_comp (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (hF : bF.IsBilimit)
    (hG : bG.IsBilimit) [F₁.Additive] [F₂.Additive] (θ : 𝟭 C ⟶ F₂ ⋙ G₁) :
    (twistedSum adj₁ adj₂ hF hG θ).unit ≫ Functor.whiskerRight bF.snd bG.pt ≫
      Functor.whiskerLeft F₂ bG.fst = θ := by
  have : G₁.Additive := adj₁.right_adjoint_additive
  set ν := mateOfUnit (G₁ := G₁) adj₂ θ with hν
  have hG₁ : (unipotent bG ν).hom ≫ bG.fst = bG.fst + bG.snd ≫ ν := by
    simp [unipotent_hom, upperEntry, Preadditive.add_comp]
  ext X
  have h₁ : G₁.map (bF.inl.app X) ≫ G₁.map (bF.snd.app X) = 0 := by
    rw [← G₁.map_comp, ← NatTrans.comp_app, bF.inl_snd, NatTrans.app_zero, G₁.map_zero]
  have h₂ : G₁.map (bF.inr.app X) ≫ G₁.map (bF.snd.app X) = 𝟙 _ := by
    rw [← G₁.map_comp, ← NatTrans.comp_app, bF.inr_snd, NatTrans.id_app, G₁.map_id]
  have hu : (biprodUnit bF bG adj₁ adj₂).app X ≫ (bG.fst + bG.snd ≫ ν).app (bF.pt.obj X) =
      adj₁.unit.app X ≫ G₁.map (bF.inl.app X) + θ.app X ≫ G₁.map (bF.inr.app X) := by
    have a₁ (Y : D) : bG.inl.app Y ≫ bG.fst.app Y = 𝟙 _ := congr_app bG.inl_fst Y
    have a₂ (Y : D) : bG.inl.app Y ≫ bG.snd.app Y = 0 := congr_app bG.inl_snd Y
    have a₃ (Y : D) : bG.inr.app Y ≫ bG.fst.app Y = 0 := congr_app bG.inr_fst Y
    have a₄ (Y : D) : bG.inr.app Y ≫ bG.snd.app Y = 𝟙 _ := congr_app bG.inr_snd Y
    have hθ := unit_comp_mateOfUnit adj₂ θ X
    simp only [biprodUnit_app, NatTrans.app_add, NatTrans.comp_app, Preadditive.comp_add,
      Preadditive.add_comp, Category.assoc, a₁, a₃, reassoc_of% a₂, reassoc_of% a₄, zero_comp,
      comp_zero, add_zero, zero_add, Category.comp_id, ν.naturality]
    rw [← hθ, Category.assoc]
  have h : ((twistedSum adj₁ adj₂ hF hG θ).unit ≫ Functor.whiskerRight bF.snd bG.pt ≫
      Functor.whiskerLeft F₂ bG.fst).app X = ((biprodUnit bF bG adj₁ adj₂).app X ≫
        ((unipotent bG ν).hom ≫ bG.fst).app (bF.pt.obj X)) ≫ G₁.map (bF.snd.app X) := by
    simp [twistedSum, biprod_unit, hν]
  rw [h, hG₁, hu, Preadditive.add_comp, Category.assoc, Category.assoc, h₁, h₂]
  simp

/-- The counit of the twisted sum on the summand `F₁` of `F`. -/
theorem map_inl_twistedSum_counit (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (hF : bF.IsBilimit)
    (hG : bG.IsBilimit) [F₁.Additive] [F₂.Additive] (θ : 𝟭 C ⟶ F₂ ⋙ G₁) {X : C} {Y : D}
    (x : X ⟶ bG.pt.obj Y) :
    F₁.map x ≫ bF.inl.app _ ≫ (twistedSum adj₁ adj₂ hF hG θ).counit.app Y =
      F₁.map (x ≫ (unipotent bG (mateOfUnit adj₂ θ)).inv.app Y ≫ bG.fst.app Y) ≫
        adj₁.counit.app Y := by
  have h₁ (X : C) : bF.inl.app X ≫ bF.fst.app X = 𝟙 _ := congr_app bF.inl_fst X
  have h₂ (X : C) : bF.inl.app X ≫ bF.snd.app X = 0 := congr_app bF.inl_snd X
  have h : (twistedSum adj₁ adj₂ hF hG θ).counit.app Y =
      bF.pt.map ((unipotent bG (mateOfUnit adj₂ θ)).inv.app Y) ≫
        (biprodCounit bF bG adj₁ adj₂).app Y := by
    simp [twistedSum, biprod_counit]
  rw [h, ← bF.inl.naturality_assoc, biprodCounit_app, Preadditive.comp_add, reassoc_of% h₁,
    reassoc_of% h₂, zero_comp, add_zero]
  simp only [Functor.map_comp, Category.assoc]

/-- The counit of the twisted sum on the summand `F₂` of `F`. -/
theorem map_inr_twistedSum_counit (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (hF : bF.IsBilimit)
    (hG : bG.IsBilimit) [F₁.Additive] [F₂.Additive] (θ : 𝟭 C ⟶ F₂ ⋙ G₁) {X : C} {Y : D}
    (x : X ⟶ bG.pt.obj Y) :
    F₂.map x ≫ bF.inr.app _ ≫ (twistedSum adj₁ adj₂ hF hG θ).counit.app Y =
      F₂.map (x ≫ (unipotent bG (mateOfUnit adj₂ θ)).inv.app Y ≫ bG.snd.app Y) ≫
        adj₂.counit.app Y := by
  have h₁ (X : C) : bF.inr.app X ≫ bF.fst.app X = 0 := congr_app bF.inr_fst X
  have h₂ (X : C) : bF.inr.app X ≫ bF.snd.app X = 𝟙 _ := congr_app bF.inr_snd X
  have h : (twistedSum adj₁ adj₂ hF hG θ).counit.app Y =
      bF.pt.map ((unipotent bG (mateOfUnit adj₂ θ)).inv.app Y) ≫
        (biprodCounit bF bG adj₁ adj₂).app Y := by
    simp [twistedSum, biprod_counit]
  rw [h, ← bF.inr.naturality_assoc, biprodCounit_app, Preadditive.comp_add, reassoc_of% h₁,
    reassoc_of% h₂, zero_comp, zero_add]
  simp only [Functor.map_comp, Category.assoc]

/-- **The components of the counit of the twisted sum** are the counit of `F₁ ⊣ G₁`, the negative of
the mate of `θ` followed by it, `0`, and the counit of `F₂ ⊣ G₂`. -/
theorem twistedSum_counit_components (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (hF : bF.IsBilimit)
    (hG : bG.IsBilimit) [F₁.Additive] [F₂.Additive] (θ : 𝟭 C ⟶ F₂ ⋙ G₁) (Y : D) :
    F₁.map (bG.inl.app Y) ≫ bF.inl.app _ ≫ (twistedSum adj₁ adj₂ hF hG θ).counit.app Y =
        adj₁.counit.app Y ∧
      F₁.map (bG.inr.app Y) ≫ bF.inl.app _ ≫ (twistedSum adj₁ adj₂ hF hG θ).counit.app Y =
        -(F₁.map ((mateOfUnit adj₂ θ).app Y) ≫ adj₁.counit.app Y) ∧
      F₂.map (bG.inl.app Y) ≫ bF.inr.app _ ≫ (twistedSum adj₁ adj₂ hF hG θ).counit.app Y = 0 ∧
      F₂.map (bG.inr.app Y) ≫ bF.inr.app _ ≫ (twistedSum adj₁ adj₂ hF hG θ).counit.app Y =
        adj₂.counit.app Y := by
  have a₁ : bG.inl.app Y ≫ bG.fst.app Y = 𝟙 _ := congr_app bG.inl_fst Y
  have a₂ : bG.inl.app Y ≫ bG.snd.app Y = 0 := congr_app bG.inl_snd Y
  have a₃ : bG.inr.app Y ≫ bG.fst.app Y = 0 := congr_app bG.inr_fst Y
  have a₄ : bG.inr.app Y ≫ bG.snd.app Y = 𝟙 _ := congr_app bG.inr_snd Y
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_inl_twistedSum_counit]
    simp [upperEntry, Preadditive.sub_comp, Preadditive.comp_sub, a₁, reassoc_of% a₂]
  · rw [map_inl_twistedSum_counit]
    simp [upperEntry, Preadditive.sub_comp, Preadditive.comp_sub, a₁, a₃, reassoc_of% a₄]
  · rw [map_inr_twistedSum_counit]
    simp [upperEntry, Preadditive.sub_comp, a₂]
  · rw [map_inr_twistedSum_counit]
    simp [upperEntry, Preadditive.sub_comp, a₂, a₄]

omit [Preadditive D] in
/-- **The automorphism `(1, ν; 0, 1)` commutes with the shifts**, if the direct sum and `θ` do, for
the mate `ν` of `θ`. -/
theorem commShift_unipotent_hom [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [F₂.CommShift ℤ] [G₁.CommShift ℤ] [G₂.CommShift ℤ]
    [bG.pt.CommShift ℤ] (hG : bG.IsBilimit) (adj₂ : F₂ ⊣ G₂) [adj₂.CommShift ℤ]
    [NatTrans.CommShift bG.inl ℤ] [NatTrans.CommShift bG.inr ℤ]
    (θ : 𝟭 C ⟶ F₂ ⋙ G₁) [NatTrans.CommShift θ ℤ] :
    NatTrans.CommShift (unipotent bG (mateOfUnit adj₂ θ)).hom ℤ := by
  have : NatTrans.CommShift (mateOfUnit (G₁ := G₁) adj₂ θ) ℤ := by
    unfold mateOfUnit
    infer_instance
  have := NatTrans.CommShift.snd_of_isBilimit (A := ℤ) hG
  rw [unipotent_hom, upperEntry]
  infer_instance

/-! ### The adjunctions `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]` -/

section Shift

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The transformation `[-1] ⟶ 𝟭` given by `ζ : 𝟭 ⟶ [1]`: the mate of `ζ` for `[1] ⊣ [-1]`. -/
def shiftMate (ζ : 𝟭 C ⟶ shiftFunctor C (1 : ℤ)) : shiftFunctor C (-1 : ℤ) ⟶ 𝟭 C :=
  mateOfUnit (shiftAdjunction C 1 (-1) (by simp)) (ζ ≫ (Functor.rightUnitor _).inv)

omit [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- `shiftMate ζ` is the mate of `ζ` for the adjunction `[1] ⊣ [-1]`. -/
theorem shiftMate_eq (ζ : 𝟭 C ⟶ shiftFunctor C (1 : ℤ)) :
    shiftMate ζ =
      mateOfUnit (shiftAdjunction C 1 (-1) (by simp)) (ζ ≫ (Functor.rightUnitor _).inv) :=
  rfl

omit [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- The components of `FourierMukai.CategoricalPreliminaries.Adjunction.shiftMate` are
`X⟦-1⟧ ⟶ X⟦-1⟧⟦1⟧ ≅ X`. -/
theorem shiftMate_app (ζ : 𝟭 C ⟶ shiftFunctor C (1 : ℤ)) (X : C) :
    (shiftMate ζ).app X = ζ.app (X⟦(-1 : ℤ)⟧) ≫
      (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by simp)).hom.app X :=
  (mateOfUnit_app (shiftAdjunction C 1 (-1) (by simp)) (ζ ≫ (Functor.rightUnitor _).inv) X).trans
    (congr_arg₂ (· ≫ ·) (Category.comp_id (ζ.app (X⟦(-1 : ℤ)⟧)))
      (shiftAdjunction_counit_app C 1 (-1) (by simp) X))

variable {bF : BinaryBicone (𝟭 C) (shiftFunctor C (1 : ℤ))}
  {bG : BinaryBicone (𝟭 C) (shiftFunctor C (-1 : ℤ))}

/-- The direct sum of the adjunctions `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]`, twisted by the automorphism of
`𝟭 ⊕ [-1]` with matrix `(1, ν; 0, 1)`, where `ν = shiftMate ζ : [-1] ⟶ 𝟭` is the mate of
`ζ : 𝟭 ⟶ [1]`. -/
def twistedShiftSum (hF : bF.IsBilimit) (hG : bG.IsBilimit) (ζ : 𝟭 C ⟶ shiftFunctor C (1 : ℤ)) :
    bF.pt ⊣ bG.pt :=
  twistedSum CategoryTheory.Adjunction.id (shiftAdjunction C 1 (-1) (by simp)) hF hG
    (ζ ≫ (Functor.rightUnitor _).inv)

/-- `twistedShiftSum hF hG ζ` is the twisted sum of `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]`. -/
theorem twistedShiftSum_eq (hF : bF.IsBilimit) (hG : bG.IsBilimit)
    (ζ : 𝟭 C ⟶ shiftFunctor C (1 : ℤ)) :
    twistedShiftSum hF hG ζ = twistedSum CategoryTheory.Adjunction.id
      (shiftAdjunction C 1 (-1) (by simp)) hF hG (ζ ≫ (Functor.rightUnitor _).inv) :=
  rfl

/-- **The components of the counit of the twisted sum of `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]`** are
`(1, -ζ, 0, 1)`, where `-ζ` stands for `X⟦-1⟧ ⟶ X⟦-1⟧⟦1⟧ ≅ X` and the last component is the
canonical isomorphism `X⟦-1⟧⟦1⟧ ≅ X`. -/
theorem twistedShiftSum_counit_components (hF : bF.IsBilimit) (hG : bG.IsBilimit)
    (ζ : 𝟭 C ⟶ shiftFunctor C (1 : ℤ)) (X : C) :
    bG.inl.app X ≫ bF.inl.app _ ≫ (twistedShiftSum hF hG ζ).counit.app X = 𝟙 X ∧
      bG.inr.app X ≫ bF.inl.app _ ≫ (twistedShiftSum hF hG ζ).counit.app X =
        -(ζ.app (X⟦(-1 : ℤ)⟧) ≫ (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by simp)).hom.app X) ∧
      (bG.inl.app X)⟦(1 : ℤ)⟧' ≫ bF.inr.app _ ≫ (twistedShiftSum hF hG ζ).counit.app X = 0 ∧
      (bG.inr.app X)⟦(1 : ℤ)⟧' ≫ bF.inr.app _ ≫ (twistedShiftSum hF hG ζ).counit.app X =
        (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by simp)).hom.app X := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := twistedSum_counit_components CategoryTheory.Adjunction.id
    (shiftAdjunction C 1 (-1) (by simp)) hF hG (ζ ≫ (Functor.rightUnitor _).inv) X
  exact ⟨h₁, h₂.trans (congr_arg Neg.neg ((Category.comp_id _).trans (shiftMate_app ζ X))), h₃,
    h₄.trans (shiftAdjunction_counit_app C 1 (-1) (by simp) X)⟩

/-- The second component of the counit, as a transformation `[-1] ⟶ 𝟭`. -/
theorem inr_comp_twistedShiftSum_counit (hF : bF.IsBilimit) (hG : bG.IsBilimit)
    (ζ : 𝟭 C ⟶ shiftFunctor C (1 : ℤ)) :
    bG.inr ≫ (Functor.rightUnitor _).inv ≫ Functor.whiskerLeft bG.pt bF.inl ≫
      (twistedShiftSum hF hG ζ).counit = -shiftMate ζ := by
  ext X
  refine Eq.trans ?_ (((twistedShiftSum_counit_components hF hG ζ X).2.1).trans
    (congr_arg Neg.neg (shiftMate_app ζ X).symm))
  exact congr_arg (bG.inr.app X ≫ ·) (Category.id_comp _)

omit [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- The entry `[-1] ⟶ 𝟭` of the automorphism `(1, ν; 0, 1)` of `𝟭 ⊕ [-1]` is `ν`. -/
theorem inr_comp_unipotent_hom_comp_fst (ν : shiftFunctor C (-1 : ℤ) ⟶ 𝟭 C) :
    bG.inr ≫ (unipotent bG ν).hom ≫ bG.fst = ν := by
  simp [upperEntry, Preadditive.add_comp, Preadditive.comp_add]

end Shift

end FourierMukai.CategoricalPreliminaries.Adjunction
