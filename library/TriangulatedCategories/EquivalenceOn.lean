/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.Defs
import TriangulatedCategories.Basic

/-!
# Functors that are equivalences on full subcategories

Full faithfulness and equivalence of a functor on full subcategories: criteria, and the unit and the
counit of an adjunction under the shift.

## Main results

* `CategoricalPreliminaries.FullyFaithfulOn.map_bijective`: if `F` restricts to a fully faithful
  functor `P → Q`, then `F` is bijective on morphisms between objects of `P`.
* `Equivalence.fullyFaithfulOn_of_bijective`: conversely, if `F` maps `P` into `Q` and is bijective
  on morphisms between objects of `P`, it restricts to a fully faithful functor `P → Q`.
* `CategoricalPreliminaries.FullyFaithfulOn.mono`: if `F` restricts to a fully faithful functor `P →
  Q`, `P' ≤ P` and `F` maps `P'` into `Q'`, then `F` restricts to a fully faithful functor `P' →
  Q'`.
* `CategoricalPreliminaries.IsEquivalenceOn.exists_iso`: if `F` induces an equivalence `P → Q`,
  every object of `Q` is isomorphic to `F A` for some `A` in `P`.
* `Equivalence.isEquivalenceOn_of_fullyFaithfulOn`: `F` induces an equivalence `P → Q` as soon as it
  restricts to a fully faithful functor `P → Q` whose image meets every isomorphism class of `Q`.
* `CategoricalPreliminaries.IsEquivalenceOn.fullyFaithfulOn`: an equivalence `P → Q` induced by `F`
  is in particular fully faithful.
* `Equivalence.isEquivalenceOn_iff`: `F` induces an equivalence `P → Q` iff it restricts to a fully
  faithful functor `P → Q` whose image meets every isomorphism class of `Q`.
* `Equivalence.isEquivalenceOn_iff_map_eq`: a fully faithful functor restricts to an equivalence `P
  → Q`, for `Q` closed under isomorphisms, if and only if `Q` is the image of `P`.
* `Equivalence.isEquivalenceOn_of_iso`: if an equivalence `G` of the full subcategories `P` and `Q`
  is isomorphic to a functor `F` on `P`, for `Q` closed under isomorphisms, then `F` restricts to an
  equivalence `P → Q`.
* `Equivalence.isEquivalenceOn_of_natIso`: to be an equivalence `P → Q` depends on the functor up to
  isomorphism.
* `Equivalence.isIso_counit_app_shift`: the counit is invertible at every shift of an object at
  which it is invertible.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Equivalence

open CategoryTheory.Pretriangulated DCAG.CategoricalPreliminaries

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- If `F` restricts to a fully faithful functor `P → Q`, then `F` is bijective on morphisms
between objects of `P`. -/
theorem _root_.DCAG.CategoricalPreliminaries.FullyFaithfulOn.map_bijective
    {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D}
    (hF : FullyFaithfulOn P Q F) {X Y : C} (hX : P X) (hY : P Y) :
    Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  obtain ⟨h, hfull, hfaith⟩ := fullyFaithfulOn_iff_exists.1 hF
  let Φ := Q.lift (P.ι ⋙ F) fun X ↦ h X.obj X.property
  refine ⟨fun a b hab ↦ ?_, fun φ ↦ ?_⟩
  · have : Φ.map (ObjectProperty.homMk a : (⟨X, hX⟩ : P.FullSubcategory) ⟶ ⟨Y, hY⟩) =
        Φ.map (ObjectProperty.homMk b) := by
      ext
      exact hab
    exact congrArg (fun g ↦ g.hom) (Φ.map_injective this)
  · refine ⟨(Φ.preimage (ObjectProperty.homMk φ : Φ.obj ⟨X, hX⟩ ⟶ Φ.obj ⟨Y, hY⟩)).hom, ?_⟩
    exact congrArg (fun g ↦ g.hom) (Φ.map_preimage (ObjectProperty.homMk φ :
      Φ.obj ⟨X, hX⟩ ⟶ Φ.obj ⟨Y, hY⟩))

/-- Conversely, if `F` maps `P` into `Q` and is bijective on morphisms between objects of `P`,
it restricts to a fully faithful functor `P → Q`. -/
theorem fullyFaithfulOn_of_bijective {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D}
    (h : ∀ X, P X → Q (F.obj X))
    (hb : ∀ X Y, P X → P Y → Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))) :
    FullyFaithfulOn P Q F := by
  refine fullyFaithfulOn_iff_exists.2 ⟨h, ⟨fun {X Y} φ ↦ ?_⟩, ⟨fun {X Y} a b hab ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := (hb X.obj Y.obj X.property Y.property).2 φ.hom
    exact ⟨ObjectProperty.homMk a, by ext; exact ha⟩
  · ext
    exact (hb X.obj Y.obj X.property Y.property).1 (congrArg (fun g ↦ g.hom) hab)

/-- If `F` restricts to a fully faithful functor `P → Q`, `P' ≤ P` and `F` maps `P'` into
`Q'`, then `F` restricts to a fully faithful functor `P' → Q'`. -/
theorem _root_.DCAG.CategoricalPreliminaries.FullyFaithfulOn.mono {P P' : ObjectProperty C}
    {Q Q' : ObjectProperty D} {F : C ⥤ D}
    (hF : FullyFaithfulOn P Q F) (hP : P' ≤ P) (h : ∀ X, P' X → Q' (F.obj X)) :
    FullyFaithfulOn P' Q' F :=
  fullyFaithfulOn_of_bijective h fun _ _ hX hY ↦
    FullyFaithfulOn.map_bijective hF (hP _ hX) (hP _ hY)

/-- If `F` induces an equivalence `P → Q`, every object of `Q` is isomorphic to `F A` for some
`A` in `P`. -/
theorem _root_.DCAG.CategoricalPreliminaries.IsEquivalenceOn.exists_iso
    {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D}
    (hF : IsEquivalenceOn P Q F) {Y : D} (hY : Q Y) : ∃ X, P X ∧ Nonempty (Y ≅ F.obj X) := by
  obtain ⟨h, _⟩ := isEquivalenceOn_iff_exists.1 hF
  let Φ := Q.lift (P.ι ⋙ F) fun X ↦ h X.obj X.property
  refine ⟨(Φ.objPreimage ⟨Y, hY⟩).obj, (Φ.objPreimage ⟨Y, hY⟩).property,
    ⟨(Q.ι.mapIso (Φ.objObjPreimageIso ⟨Y, hY⟩)).symm⟩⟩

/-- `F` induces an equivalence `P → Q` as soon as it restricts to a fully faithful functor
`P → Q` whose image meets every isomorphism class of `Q`. -/
theorem isEquivalenceOn_of_fullyFaithfulOn {P : ObjectProperty C} {Q : ObjectProperty D}
    {F : C ⥤ D} (hF : FullyFaithfulOn P Q F)
    (hes : ∀ Y, Q Y → ∃ X, P X ∧ Nonempty (Y ≅ F.obj X)) : IsEquivalenceOn P Q F := by
  obtain ⟨h, hfull, hfaith⟩ := fullyFaithfulOn_iff_exists.1 hF
  refine isEquivalenceOn_iff_exists.2
    ⟨h, { full := hfull, faithful := hfaith, essSurj := ⟨fun Y ↦ ?_⟩ }⟩
  obtain ⟨X, hX, ⟨e⟩⟩ := hes Y.obj Y.property
  exact ⟨⟨X, hX⟩, ⟨Q.isoMk e.symm⟩⟩

end DCAG.Equivalence

namespace DCAG.CategoricalPreliminaries

open Opposite

universe u

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- An equivalence `P → Q` induced by `F` is in particular fully faithful. -/
theorem IsEquivalenceOn.fullyFaithfulOn {P : ObjectProperty C} {Q : ObjectProperty D}
    {F : C ⥤ D} (hF : IsEquivalenceOn P Q F) : FullyFaithfulOn P Q F := by
  obtain ⟨h, _⟩ := isEquivalenceOn_iff_exists.1 hF
  exact fullyFaithfulOn_iff_exists.2 ⟨h, inferInstance, inferInstance⟩

end DCAG.CategoricalPreliminaries

namespace DCAG.Equivalence

section

open CategoryTheory.Pretriangulated DCAG.CategoricalPreliminaries

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- `F` induces an equivalence `P → Q` iff it restricts to a fully faithful functor `P → Q`
whose image meets every isomorphism class of `Q`. -/
theorem isEquivalenceOn_iff {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D} :
    IsEquivalenceOn P Q F ↔
      FullyFaithfulOn P Q F ∧ ∀ Y, Q Y → ∃ X, P X ∧ Nonempty (Y ≅ F.obj X) :=
  ⟨fun hF ↦ ⟨hF.fullyFaithfulOn, fun _ hY ↦ IsEquivalenceOn.exists_iso hF hY⟩,
    fun ⟨h, hes⟩ ↦ isEquivalenceOn_of_fullyFaithfulOn h hes⟩

/-- A fully faithful functor restricts to an equivalence `P → Q`, for `Q` closed under isomorphisms,
if and only if `Q` is the image of `P`. -/
theorem isEquivalenceOn_iff_map_eq (F : C ⥤ D) [F.Full] [F.Faithful] {P : ObjectProperty C}
    {Q : ObjectProperty D} [Q.IsClosedUnderIsomorphisms] : IsEquivalenceOn P Q F ↔ P.map F = Q := by
  rw [isEquivalenceOn_iff_exists]
  constructor
  · rintro ⟨h, hF⟩
    refine le_antisymm (fun Y ⟨X, hX, ⟨e⟩⟩ ↦ Q.prop_of_iso e (h X hX)) fun Y hY ↦ ?_
    obtain ⟨X, ⟨e⟩⟩ := hF.essSurj.mem_essImage ⟨Y, hY⟩
    exact ⟨X.obj, X.property, ⟨Q.ι.mapIso e⟩⟩
  · rintro rfl
    refine ⟨fun X ↦ P.prop_map_obj F, { essSurj := ⟨?_⟩ }⟩
    rintro ⟨Y, X, hX, ⟨e⟩⟩
    exact ⟨⟨X, hX⟩, ⟨(P.map F).isoMk e⟩⟩

/-- If an equivalence `G` of the full subcategories `P` and `Q` is isomorphic to a functor `F` on
`P`, for `Q` closed under isomorphisms, then `F` restricts to an equivalence `P → Q`. -/
theorem isEquivalenceOn_of_iso {F : C ⥤ D} {P : ObjectProperty C} {Q : ObjectProperty D}
    [Q.IsClosedUnderIsomorphisms] (G : P.FullSubcategory ⥤ Q.FullSubcategory) [G.IsEquivalence]
    (α : G ⋙ Q.ι ≅ P.ι ⋙ F) : IsEquivalenceOn P Q F :=
  isEquivalenceOn_iff_exists.2
    ⟨fun X hX ↦ Q.prop_of_iso (α.app ⟨X, hX⟩) (G.obj ⟨X, hX⟩).property,
      Functor.isEquivalence_of_iso
        (Functor.fullyFaithfulCancelRight Q.ι (G := Q.lift (P.ι ⋙ F) _) α)⟩

/-- To be an equivalence between subcategories depends on the functor up to isomorphism. -/
theorem isEquivalenceOn_of_natIso {P : ObjectProperty C} {R : ObjectProperty D}
    [R.IsClosedUnderIsomorphisms] {F F' : C ⥤ D} (e : F ≅ F') (hF : IsEquivalenceOn P R F) :
    IsEquivalenceOn P R F' :=
  have := hF.choose_spec
  isEquivalenceOn_of_iso (R.lift (P.ι ⋙ F) (fun X ↦ hF.choose X.obj X.property))
    (P.ι.isoWhiskerLeft e)

end

section

open CategoryTheory.Pretriangulated

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {D : Type u₂} [Category.{v₂} D]
    [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] {F : C ⥤ D} {R : D ⥤ C} (adj : F ⊣ R) [F.CommShift ℤ] [F.IsTriangulated]

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive D] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [F.IsTriangulated] in
/-- The counit is invertible at every shift of an object at which it is invertible. -/
theorem isIso_counit_app_shift {Y : D} (hY : IsIso (adj.counit.app Y)) (n : ℤ) :
    IsIso (adj.counit.app (Y⟦n⟧)) := by
  let _ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  rw [NatTrans.app_shift adj.counit n Y]
  infer_instance

end

end DCAG.Equivalence
