/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Tags.Attribute
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Dense subcategories and functors with dense image

A full subcategory of a category is dense if every object is a direct summand of one of its objects.
A functor has dense image if its essential image is dense.

## Main definitions

* `CategoryTheory.ObjectProperty.IsRetractDense`: dense full subcategories.
* `CategoryTheory.Functor.HasRetractDenseImage`: functors with dense image.

## Main results

* `CategoryTheory.Retract.exists_biprod_iso`: in a pretriangulated category, a retract is a direct
  summand.
* `CategoryTheory.ObjectProperty.isRetractDense_iff`,
  `CategoryTheory.ObjectProperty.isRetractDense_iff_exists_biprod_iso`: density in terms of
  retracts and, in a pretriangulated category, of direct summands.
* `CategoryTheory.Functor.hasRetractDenseImage_iff`: the condition in terms of the functor.
* `CategoryTheory.Functor.full_and_faithful_and_essSurj_and_hasRetractDenseImage_iff`: these
  properties are invariant under equivalences.

## References

* [Lan26m] P. Lank, Definition 3.2.

## Tags

dense subcategory, direct summand, essential image
-/

@[expose] public section

namespace CategoryTheory

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']

/-- **Definition 3.2** (`def:dense`), subcategories: the full subcategory of the objects with
property `P` is dense if every object of the category is a direct summand of an object with
property `P`.

Source statement: "A full subcategory $\mathcal{E}$ of a triangulated category $\mathcal{B}$ is
\textbf{dense} if every object of $\mathcal{B}$ is a direct summand of an object of $\mathcal{E}$."
It is defined in every category, with retracts as the direct summands: the closure of `P` under
retracts is everything.  In a triangulated category these are the same
(`isRetractDense_iff_exists_biprod_iso`). -/
@[paper Lan26m "def:dense"]
def ObjectProperty.IsRetractDense (P : ObjectProperty C) : Prop :=
  P.retractClosure = ⊤

open Limits Pretriangulated in
/-- In a pretriangulated category, a retract is a direct summand. -/
theorem Retract.exists_biprod_iso [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {X Y : C} (r : Retract X Y) :
    ∃ Z, Nonempty (Y ≅ X ⊞ Z) := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle r.i
  have h₀ : h ≫ r.i⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  have h₁ : h = 0 := by
    rw [← cancel_mono (r.i⟦(1 : ℤ)⟧'), h₀, zero_comp]
  obtain ⟨e, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT h₁
  exact ⟨Z, ⟨e⟩⟩

namespace ObjectProperty

/-- The full subcategory of the objects with property `P` is dense if and only if every object is a
retract of an object with property `P`. -/
theorem isRetractDense_iff (P : ObjectProperty C) :
    P.IsRetractDense ↔ ∀ X, ∃ Y, P Y ∧ Nonempty (Retract X Y) := by
  simp [IsRetractDense, funext_iff, prop_retractClosure_iff]

open Limits Pretriangulated in
/-- In a pretriangulated category, the full subcategory of the objects with property `P` is dense if
and only if every object is a direct summand of an object with property `P`. -/
theorem isRetractDense_iff_exists_biprod_iso [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : ObjectProperty C) :
    P.IsRetractDense ↔ ∀ X, ∃ Y Z, P Y ∧ Nonempty (Y ≅ X ⊞ Z) := by
  refine P.isRetractDense_iff.trans (forall_congr' fun X ↦ exists_congr fun Y ↦ ?_)
  exact ⟨fun ⟨hY, ⟨r⟩⟩ ↦ r.exists_biprod_iso.imp fun _ e ↦ ⟨hY, e⟩, fun ⟨Z, hY, ⟨e⟩⟩ ↦
    ⟨hY, ⟨⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩⟩⟩⟩

end ObjectProperty

namespace Functor

/-- **Definition 3.2** (`def:dense`), functors: the essential image of the functor is dense. An
exact functor is fully faithful with dense image if it is full, faithful and has this property.

Source statement: "An exact functor is \textbf{fully faithful with dense image} if it is fully
faithful and its essential image is dense." -/
@[paper Lan26m "def:dense" "(functors)"]
def HasRetractDenseImage (F : C ⥤ D) : Prop :=
  F.essImage.IsRetractDense

/-- A functor `F` has dense image if and only if every object is a retract of some `F(X)`. -/
theorem hasRetractDenseImage_iff (F : C ⥤ D) :
    F.HasRetractDenseImage ↔ ∀ Y, ∃ X, Nonempty (Retract Y (F.obj X)) :=
  F.essImage.isRetractDense_iff.trans <| forall_congr' fun _ ↦
    ⟨fun ⟨_, ⟨X, ⟨e⟩⟩, ⟨r⟩⟩ ↦ ⟨X, ⟨r.trans (.ofIso e.symm)⟩⟩,
      fun ⟨X, h⟩ ↦ ⟨_, F.obj_mem_essImage X, h⟩⟩

/-- An essentially surjective functor has dense image. -/
theorem HasRetractDenseImage.of_essSurj (F : C ⥤ D) [F.EssSurj] : F.HasRetractDenseImage :=
  F.hasRetractDenseImage_iff.2 fun Y ↦ ⟨_, ⟨.ofIso (F.objObjPreimageIso Y).symm⟩⟩

variable {F : C ⥤ D} {F' : C' ⥤ D'} (E : C ⥤ C') [E.IsEquivalence] (H : D ⥤ D') [H.IsEquivalence]
  (α : F ⋙ H ≅ E ⋙ F')

include α in
/-- Let `F` and `F'` be functors that correspond to each other under equivalences of their sources
and targets. Then `F` is full, faithful, essentially surjective, or has dense image if and only if
`F'` has the same property. -/
theorem full_and_faithful_and_essSurj_and_hasRetractDenseImage_iff :
    (F.Full ↔ F'.Full) ∧ (F.Faithful ↔ F'.Faithful) ∧ (F.EssSurj ↔ F'.EssSurj) ∧
      (F.HasRetractDenseImage ↔ F'.HasRetractDenseImage) := by
  let β : E.inv ⋙ F ⋙ H ≅ F' := isoWhiskerLeft E.inv α ≪≫ (associator _ _ _).symm ≪≫
    isoWhiskerRight E.asEquivalence.counitIso F' ≪≫ F'.leftUnitor
  have : (E ⋙ F').Full → F.Full := fun _ ↦ have := Full.of_iso α.symm; .of_comp_faithful F H
  refine ⟨⟨fun _ ↦ .of_iso β, fun _ ↦ this inferInstance⟩,
    ⟨fun _ ↦ .of_iso β, fun _ ↦ have := Faithful.of_iso α.symm; .of_comp F H⟩,
    ⟨fun _ ↦ essSurj_of_iso β, fun _ ↦ have := essSurj_of_iso α.symm; ⟨fun Y ↦ ?_⟩⟩, ?_⟩
  · exact ⟨(F ⋙ H).objPreimage (H.obj Y), ⟨H.preimageIso ((F ⋙ H).objObjPreimageIso _)⟩⟩
  · rw [hasRetractDenseImage_iff, hasRetractDenseImage_iff]
    refine ⟨fun h Y ↦ ?_, fun h Y ↦ ?_⟩
    · obtain ⟨X, ⟨r⟩⟩ := h (H.objPreimage Y)
      exact ⟨E.obj X, ⟨(Retract.ofIso (H.objObjPreimageIso Y).symm).trans
        ((r.map H).trans (.ofIso (α.app X)))⟩⟩
    · obtain ⟨X, ⟨r⟩⟩ := h (H.obj Y)
      let r' := r.trans (.ofIso (F'.mapIso (E.objObjPreimageIso X).symm ≪≫
        (α.app (E.objPreimage X)).symm))
      exact ⟨E.objPreimage X, ⟨⟨H.preimage r'.i, H.preimage r'.r, H.map_injective (by simp)⟩⟩⟩

end Functor

end CategoryTheory
