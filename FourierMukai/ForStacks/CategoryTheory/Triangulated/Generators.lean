/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import StacksFrontier.CategoryTheory.Triangulated.Generators
import StacksFrontier.CategoryTheory.Triangulated.OperationsOnFullSubcategories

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
-/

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
  have : (P.map F).Nonempty := nonempty_of_prop (P.prop_map_obj F hX₀)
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

end CategoryTheory.ObjectProperty
