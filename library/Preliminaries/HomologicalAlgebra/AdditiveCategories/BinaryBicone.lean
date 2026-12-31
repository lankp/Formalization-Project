/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Adjunction.Biprod

/-!
# Direct sums given by binary bicones

Constructions with direct sums in a preadditive category that are given as binary bicones, and in
particular with direct sums of functors.

## Main definitions

* `CategoryTheory.Limits.BinaryBicone.isoOfIsBilimit`: two direct sums of the same objects are
  isomorphic.
* `CategoryTheory.Limits.BinaryBicone.whiskerLeft`,
  `CategoryTheory.Limits.BinaryBicone.whiskerRight`: the composite of a functor with a direct sum of
  functors, by Mathlib's `CategoryTheory.Functor.mapBinaryBicone`.

## Main results

* `CategoryTheory.Limits.BinaryBicone.commShift_isoOfIsBilimit_hom`: the isomorphism between two
  direct sums of functors commutes with the shifts.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Limits.BinaryBicone

section

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {X₁ X₂ : C}

/-- Two direct sums of the same objects are isomorphic. -/
@[simps]
def isoOfIsBilimit {b b' : BinaryBicone X₁ X₂} (hb : b.IsBilimit) (hb' : b'.IsBilimit) :
    b.pt ≅ b'.pt where
  hom := b.fst ≫ b'.inl + b.snd ≫ b'.inr
  inv := b'.fst ≫ b.inl + b'.snd ≫ b.inr
  hom_inv_id := by
    simpa [Preadditive.add_comp, Preadditive.comp_add] using IsBilimit.binary_total hb
  inv_hom_id := by
    simpa [Preadditive.add_comp, Preadditive.comp_add] using IsBilimit.binary_total hb'

/-- The isomorphism between two direct sums of the same two objects commutes with the first
projections. -/
theorem isoOfIsBilimit_hom_fst {b b' : BinaryBicone X₁ X₂} (hb : b.IsBilimit)
    (hb' : b'.IsBilimit) : (isoOfIsBilimit hb hb').hom ≫ b'.fst = b.fst := by
  simp [Preadditive.add_comp]

/-- The isomorphism between two direct sums of the same two objects commutes with the second
projections. -/
theorem isoOfIsBilimit_hom_snd {b b' : BinaryBicone X₁ X₂} (hb : b.IsBilimit)
    (hb' : b'.IsBilimit) : (isoOfIsBilimit hb hb').hom ≫ b'.snd = b.snd := by
  simp [Preadditive.add_comp]

/-- The isomorphism between two direct sums of the same two objects commutes with the first
inclusions. -/
theorem inl_isoOfIsBilimit_hom {b b' : BinaryBicone X₁ X₂} (hb : b.IsBilimit)
    (hb' : b'.IsBilimit) : b.inl ≫ (isoOfIsBilimit hb hb').hom = b'.inl := by
  simp [Preadditive.comp_add]

/-- The isomorphism between two direct sums of the same two objects commutes with the second
inclusions. -/
theorem inr_isoOfIsBilimit_hom {b b' : BinaryBicone X₁ X₂} (hb : b.IsBilimit)
    (hb' : b'.IsBilimit) : b.inr ≫ (isoOfIsBilimit hb hb').hom = b'.inr := by
  simp [Preadditive.comp_add]

end

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {E : Type u₃}
  [Category.{v₃} E]

/-- The composite of a functor `F` with a direct sum of functors, as a direct sum: the image of the
direct sum under the whiskering functor (Mathlib's `CategoryTheory.Functor.mapBinaryBicone`). -/
def whiskerLeft [Preadditive E] (F : C ⥤ D) {G₁ G₂ : D ⥤ E} (b : BinaryBicone G₁ G₂) :
    BinaryBicone (F ⋙ G₁) (F ⋙ G₂) :=
  ((Functor.whiskeringLeft C D E).obj F).mapBinaryBicone b

@[simp]
theorem whiskerLeft_pt [Preadditive E] (F : C ⥤ D) {G₁ G₂ : D ⥤ E}
    (b : BinaryBicone G₁ G₂) : (b.whiskerLeft F).pt = F ⋙ b.pt :=
  rfl

@[simp]
theorem whiskerLeft_fst [Preadditive E] (F : C ⥤ D) {G₁ G₂ : D ⥤ E}
    (b : BinaryBicone G₁ G₂) :
    (b.whiskerLeft F).fst = Functor.whiskerLeft F b.fst :=
  rfl

@[simp]
theorem whiskerLeft_snd [Preadditive E] (F : C ⥤ D) {G₁ G₂ : D ⥤ E}
    (b : BinaryBicone G₁ G₂) :
    (b.whiskerLeft F).snd = Functor.whiskerLeft F b.snd :=
  rfl

@[simp]
theorem whiskerLeft_inl [Preadditive E] (F : C ⥤ D) {G₁ G₂ : D ⥤ E}
    (b : BinaryBicone G₁ G₂) :
    (b.whiskerLeft F).inl = Functor.whiskerLeft F b.inl :=
  rfl

@[simp]
theorem whiskerLeft_inr [Preadditive E] (F : C ⥤ D) {G₁ G₂ : D ⥤ E}
    (b : BinaryBicone G₁ G₂) :
    (b.whiskerLeft F).inr = Functor.whiskerLeft F b.inr :=
  rfl

/-- `CategoryTheory.Limits.BinaryBicone.whiskerLeft` is a direct sum if the given bicone is. -/
def isBilimitWhiskerLeft [Preadditive E] (F : C ⥤ D) {G₁ G₂ : D ⥤ E} {b : BinaryBicone G₁ G₂}
    (hb : b.IsBilimit) : (b.whiskerLeft F).IsBilimit :=
  have := preservesBinaryBiproducts_of_preservesBiproducts ((Functor.whiskeringLeft C D E).obj F)
  isBinaryBilimitOfPreserves ((Functor.whiskeringLeft C D E).obj F) hb

/-- The composite of a direct sum of functors with an additive functor `G`, as a direct sum: the
image of the direct sum under the whiskering functor (Mathlib's
`CategoryTheory.Functor.mapBinaryBicone`). -/
def whiskerRight [Preadditive D] [Preadditive E] {F₁ F₂ : C ⥤ D} (b : BinaryBicone F₁ F₂)
    (G : D ⥤ E) [G.Additive] : BinaryBicone (F₁ ⋙ G) (F₂ ⋙ G) :=
  ((Functor.whiskeringRight C D E).obj G).mapBinaryBicone b

@[simp]
theorem whiskerRight_pt [Preadditive D] [Preadditive E] {F₁ F₂ : C ⥤ D}
    (b : BinaryBicone F₁ F₂) (G : D ⥤ E) [G.Additive] : (b.whiskerRight G).pt = b.pt ⋙ G :=
  rfl

@[simp]
theorem whiskerRight_fst [Preadditive D] [Preadditive E] {F₁ F₂ : C ⥤ D}
    (b : BinaryBicone F₁ F₂) (G : D ⥤ E) [G.Additive] :
    (b.whiskerRight G).fst = Functor.whiskerRight b.fst G :=
  rfl

@[simp]
theorem whiskerRight_snd [Preadditive D] [Preadditive E] {F₁ F₂ : C ⥤ D}
    (b : BinaryBicone F₁ F₂) (G : D ⥤ E) [G.Additive] :
    (b.whiskerRight G).snd = Functor.whiskerRight b.snd G :=
  rfl

@[simp]
theorem whiskerRight_inl [Preadditive D] [Preadditive E] {F₁ F₂ : C ⥤ D}
    (b : BinaryBicone F₁ F₂) (G : D ⥤ E) [G.Additive] :
    (b.whiskerRight G).inl = Functor.whiskerRight b.inl G :=
  rfl

@[simp]
theorem whiskerRight_inr [Preadditive D] [Preadditive E] {F₁ F₂ : C ⥤ D}
    (b : BinaryBicone F₁ F₂) (G : D ⥤ E) [G.Additive] :
    (b.whiskerRight G).inr = Functor.whiskerRight b.inr G :=
  rfl

/-- `CategoryTheory.Limits.BinaryBicone.whiskerRight` is a direct sum if the given bicone is. -/
def isBilimitWhiskerRight [Preadditive D] [Preadditive E] {F₁ F₂ : C ⥤ D}
    {b : BinaryBicone F₁ F₂} (hb : b.IsBilimit) (G : D ⥤ E) [G.Additive] :
    (b.whiskerRight G).IsBilimit :=
  have := preservesBinaryBiproducts_of_preservesBiproducts ((Functor.whiskeringRight C D E).obj G)
  isBinaryBilimitOfPreserves ((Functor.whiskeringRight C D E).obj G) hb

/-! ### Direct sums of functors that commute with the shifts -/

section Shift

variable {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A] [Preadditive D]

section OfIso

variable {F₁ F₂ G₁ G₂ : C ⥤ D} (b : BinaryBicone F₁ F₂) [b.pt.CommShift A] (e₁ : F₁ ≅ G₁)
  (e₂ : F₂ ≅ G₂)

instance instCommShiftPtOfIso : (b.ofIso e₁ e₂).pt.CommShift A :=
  inferInstanceAs (b.pt.CommShift A)

variable [F₁.CommShift A] [F₂.CommShift A] [G₁.CommShift A] [G₂.CommShift A]
  [NatTrans.CommShift e₁.hom A] [NatTrans.CommShift e₂.hom A]

instance instCommShiftOfIsoFst [NatTrans.CommShift b.fst A] :
    NatTrans.CommShift (b.ofIso e₁ e₂).fst A :=
  inferInstanceAs (NatTrans.CommShift (b.fst ≫ e₁.hom) A)

instance instCommShiftOfIsoSnd [NatTrans.CommShift b.snd A] :
    NatTrans.CommShift (b.ofIso e₁ e₂).snd A :=
  inferInstanceAs (NatTrans.CommShift (b.snd ≫ e₂.hom) A)

instance instCommShiftOfIsoInl [NatTrans.CommShift b.inl A] :
    NatTrans.CommShift (b.ofIso e₁ e₂).inl A :=
  inferInstanceAs (NatTrans.CommShift (e₁.inv ≫ b.inl) A)

instance instCommShiftOfIsoInr [NatTrans.CommShift b.inr A] :
    NatTrans.CommShift (b.ofIso e₁ e₂).inr A :=
  inferInstanceAs (NatTrans.CommShift (e₂.inv ≫ b.inr) A)

end OfIso

section Whisker

variable [HasShift E A] [Preadditive E]

section Left

variable (F : C ⥤ D) [F.CommShift A] {G₁ G₂ : D ⥤ E} (b : BinaryBicone G₁ G₂) [b.pt.CommShift A]

instance instCommShiftPtWhiskerLeft : (b.whiskerLeft F).pt.CommShift A :=
  inferInstanceAs ((F ⋙ b.pt).CommShift A)

variable [G₁.CommShift A] [G₂.CommShift A]

instance instCommShiftWhiskerLeftInl [NatTrans.CommShift b.inl A] :
    NatTrans.CommShift (b.whiskerLeft F).inl A :=
  inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft F b.inl) A)

instance instCommShiftWhiskerLeftInr [NatTrans.CommShift b.inr A] :
    NatTrans.CommShift (b.whiskerLeft F).inr A :=
  inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft F b.inr) A)

end Left

section Right

variable {F₁ F₂ : C ⥤ D} (b : BinaryBicone F₁ F₂) [b.pt.CommShift A] (G : D ⥤ E) [G.Additive]
  [G.CommShift A]

instance instCommShiftPtWhiskerRight : (b.whiskerRight G).pt.CommShift A :=
  inferInstanceAs ((b.pt ⋙ G).CommShift A)

variable [F₁.CommShift A] [F₂.CommShift A]

instance instCommShiftWhiskerRightInl [NatTrans.CommShift b.inl A] :
    NatTrans.CommShift (b.whiskerRight G).inl A :=
  inferInstanceAs (NatTrans.CommShift (Functor.whiskerRight b.inl G) A)

instance instCommShiftWhiskerRightInr [NatTrans.CommShift b.inr A] :
    NatTrans.CommShift (b.whiskerRight G).inr A :=
  inferInstanceAs (NatTrans.CommShift (Functor.whiskerRight b.inr G) A)

end Right

end Whisker

/-- The isomorphism between two direct sums of the same functors commutes with the shifts, if the
projections of the first and the inclusions of the second do. -/
theorem commShift_isoOfIsBilimit_hom [∀ a : A, (shiftFunctor D a).Additive] {F₁ F₂ : C ⥤ D}
    [F₁.CommShift A] [F₂.CommShift A] {b b' : BinaryBicone F₁ F₂} (hb : b.IsBilimit)
    (hb' : b'.IsBilimit) [b.pt.CommShift A] [b'.pt.CommShift A] [NatTrans.CommShift b.fst A]
    [NatTrans.CommShift b.snd A] [NatTrans.CommShift b'.inl A] [NatTrans.CommShift b'.inr A] :
    NatTrans.CommShift (isoOfIsBilimit hb hb').hom A :=
  NatTrans.CommShift.instAdd (b.fst ≫ b'.inl) (b.snd ≫ b'.inr)

end Shift

end CategoryTheory.Limits.BinaryBicone
