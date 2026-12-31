/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Ring
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Preliminaries.DerivedCategories.Quotient

/-!
# Objects killed by an exact functor

The objects that a triangulated functor sends to zero form a triangulated subcategory (AxiomMath's
`CategoryTheory.Functor.isTriangulated_and_isSaturated_kernel`, [Stacks, Tag 05RC]) closed under
direct summands, so an object finitely built from `P`, that is, in the triangulated envelope of `P`,
is killed by every such functor that kills `P`.

## Main results

* `CategoryTheory.Functor.isZero_obj_of_triangEnvelope_singleton`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 05RC.
-/

public section

namespace CategoryTheory.Functor

open Limits Pretriangulated

/-- An object finitely built from `P` vanishes under every exact functor that kills `P`
(the objects killed by the functor form a triangulated subcategory closed under direct summands). -/
theorem isZero_obj_of_triangEnvelope_singleton {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ]
    [F.IsTriangulated] {P E : C} (hP : IsZero (F.obj P))
    (hE : (ObjectProperty.singleton P).triangEnvelope E) : IsZero (F.obj E) := by
  have := F.isTriangulated_and_isSaturated_kernel.1
  have : F.kernel.IsStableUnderRetracts :=
    ⟨fun r hY ↦ (IsZero.iff_id_eq_zero _).2 (by
      rw [← F.map_id, ← r.retract, F.map_comp, hY.eq_of_tgt (F.map r.i) 0, zero_comp])⟩
  have h : (ObjectProperty.singleton P).triangEnvelope ≤ F.kernel := by
    rw [ObjectProperty.triangEnvelope_le_iff]
    rintro _ ⟨⟩
    exact hP
  exact h E hE

end CategoryTheory.Functor
