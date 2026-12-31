/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.DerivedCategories.FullSubcategoryEnvelope
public import Preliminaries.DerivedCategories.Generators
public import Preliminaries.DerivedCategories.OperationsOnFullSubcategories

/-!
# Thick envelopes along triangulated functors

A triangulated functor `F` carries the thick envelope `⟨P⟩` of a property `P` of objects (the
smallest triangulated property closed under retracts containing `P`,
`CategoryTheory.ObjectProperty.triangEnvelope`) into the thick envelope of the image of `P`.
The inverse image of `⟨F(P)⟩` is closed under retracts by AxiomMath's
`CategoryTheory.ObjectProperty.isStableUnderRetracts_inverseImage`.

## Main results

* `CategoryTheory.ObjectProperty.triangEnvelope_le_inverseImage_triangEnvelope_map`:
  `⟨P⟩ ⊆ F⁻¹⟨F(P)⟩` for a triangulated functor `F`.
* `CategoryTheory.ObjectProperty.triangEnvelope_map_le`: the same, as `F(⟨P⟩) ⊆ ⟨F(P)⟩`.
* `CategoryTheory.ObjectProperty.triangEnvelope_singleton_biproduct`: a finite direct sum has the
  thick envelope of the family of its summands.
* `CategoryTheory.ObjectProperty.triangEnvelope_singleton_biprod`: the summands of `X ⊞ Y` lie in
  its thick envelope.
* `CategoryTheory.ObjectProperty.le_triangEnvelope_singleton_obj`: classical generators along an
  essentially dense functor.
* `CategoryTheory.ObjectProperty.triangEnvelope_singleton_eq_top_of_le`: classical generators of a
  triangulated subcategory.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D]

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]

/-- **A triangulated functor carries a thick envelope into a thick envelope**: every object of
`⟨P⟩` is sent by `F` into `⟨F(P)⟩`. -/
theorem triangEnvelope_le_inverseImage_triangEnvelope_map (P : ObjectProperty C) [P.Nonempty]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    P.triangEnvelope ≤ (P.map F).triangEnvelope.inverseImage F := by
  obtain ⟨X₀, hX₀⟩ := P.exists_prop_of_nonempty
  have := isStableUnderRetracts_inverseImage (P.map F).triangEnvelope F
  rw [triangEnvelope_le_iff]
  exact fun X hX ↦ le_triangEnvelope _ _ (P.prop_map_obj F hX)

/-- **A triangulated functor carries a thick envelope into a thick envelope**, as
`F(⟨P⟩) ⊆ ⟨F(P)⟩`. -/
theorem triangEnvelope_map_le (P : ObjectProperty C) [P.Nonempty] (F : C ⥤ D) [F.CommShift ℤ]
    [F.IsTriangulated] : P.triangEnvelope.map F ≤ (P.map F).triangEnvelope := by
  rintro _ ⟨X, hX, ⟨e⟩⟩
  exact (P.map F).triangEnvelope.prop_of_iso e
    (triangEnvelope_le_inverseImage_triangEnvelope_map P F X hX)

/-- **The image of a classical generator under an essentially dense functor is a classical
generator**: if `P ⊆ ⟨G⟩` and every object of `Q` is a direct summand of `F(X)` for an object `X` of
`P`, then `Q ⊆ ⟨F(G)⟩`. -/
theorem le_triangEnvelope_singleton_obj (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {P : ObjectProperty C} {Q : ObjectProperty D} {G : C} (hG : P ≤ (singleton G).triangEnvelope)
    (hF : ∀ Y, Q Y → ∃ X, P X ∧ Nonempty (Retract Y (F.obj X))) :
    Q ≤ (singleton (F.obj G)).triangEnvelope := by
  have := isStableUnderRetracts_inverseImage (singleton (F.obj G)).triangEnvelope F
  have h : (singleton G).triangEnvelope ≤ (singleton (F.obj G)).triangEnvelope.inverseImage F := by
    rw [triangEnvelope_le_iff, singleton_le_iff]
    exact le_triangEnvelope _ _ (by simp)
  intro Y hY
  obtain ⟨X, hX, ⟨r⟩⟩ := hF Y hY
  exact prop_of_retract _ r (h X (hG X hX))

omit [IsTriangulated D] in
/-- An object of a triangulated subcategory which is finitely built in the ambient category from
objects `Q` of the subcategory is finitely built from them in the subcategory. -/
theorem triangEnvelope_of_triangEnvelope_map_ι (P : ObjectProperty D) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (Q : ObjectProperty P.FullSubcategory) {X : P.FullSubcategory}
    (h : (Q.map P.ι).triangEnvelope X.obj) : Q.triangEnvelope X := by
  obtain ⟨n, hn⟩ := (prop_triangEnvelope_iff _ _).1 h
  exact triangEnvelopeIter_le_triangEnvelope _ _ _
    (triangEnvelopeIter_of_triangEnvelopeIter_map_ι P _ n hn)

/-- If an object `G` of a triangulated subcategory finitely builds all its objects in the ambient
category, then it is a classical generator of the subcategory. -/
theorem triangEnvelope_singleton_eq_top_of_le (P : ObjectProperty D) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (G : P.FullSubcategory)
    (h : P ≤ (singleton G.obj).triangEnvelope) : (singleton G).triangEnvelope = ⊤ := by
  refine top_le_iff.1 fun X _ ↦ triangEnvelope_of_triangEnvelope_map_ι P _ ?_
  have hG : (singleton G).map P.ι G.obj := prop_map_obj _ P.ι (by simp)
  refine (triangEnvelope_le_iff _).2 ?_ _ (h X.obj X.property)
  rw [singleton_le_iff]
  exact le_triangEnvelope _ _ hG

/-- **The thick envelope of a finite direct sum is that of its summands**:
`⟨⨁ X_r⟩ = ⟨X_r | r⟩`. -/
theorem triangEnvelope_singleton_biproduct {ι : Type*} [Finite ι] [Nonempty ι] (X : ι → D)
    [HasBiproduct X] :
    (singleton (⨁ X)).triangEnvelope = (ofObj X).triangEnvelope := by
  refine le_antisymm ?_ ?_
  · rw [triangEnvelope_le_iff, singleton_le_iff]
    exact prop_of_isLimit_fan _ (biproduct.isLimit X) fun r ↦
      le_triangEnvelope _ _ (ofObj_apply X r)
  · rw [triangEnvelope_le_iff, ofObj_le_iff]
    exact fun r ↦ prop_of_retract _ ⟨biproduct.ι X r, biproduct.π X r, biproduct.ι_π_self X r⟩
      (le_triangEnvelope _ _ (by simp))

omit [IsTriangulated D] in
/-- The summands of a direct sum `X ⊞ Y` lie in its thick envelope. -/
theorem triangEnvelope_singleton_biprod (X Y : D) [HasBinaryBiproduct X Y] :
    (singleton (X ⊞ Y)).triangEnvelope X ∧ (singleton (X ⊞ Y)).triangEnvelope Y :=
  have h := le_triangEnvelope _ _ ((singleton_iff (X ⊞ Y) _).2 rfl)
  ⟨prop_of_retract _ (BinaryBiproduct.bicone X Y).retract_left h,
    prop_of_retract _ (BinaryBiproduct.bicone X Y).retract_right h⟩

end CategoryTheory.ObjectProperty
