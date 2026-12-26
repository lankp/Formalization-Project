/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.TStructure.FinitelyBuilt
public import Mathlib.Data.Int.Interval
public import StacksCore.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
# The direct sum of the cohomology objects of a bounded object

An object which is bounded for a t-structure has finitely many nonzero cohomology objects, so their
direct sum exists without further hypotheses on the category.

## Main results

* `CategoryTheory.Triangulated.TStructure.hasCoproduct_cohomology`: the cohomology objects of a
  bounded object for a t-structure have a direct sum.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- The cohomology objects of a bounded object have a direct sum: only finitely many of them are
nonzero (AxiomMath's `CategoryTheory.Limits.hasCoproduct_of_finite_not_isZero`). -/
theorem hasCoproduct_cohomology {X : C} (hX : t.bounded X) :
    HasCoproduct fun i : ℤ ↦ (t.cohomology i).obj X := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hX
  have := ha
  have := hb
  refine hasCoproduct_of_finite_not_isZero _ ((Set.finite_Icc a b).subset fun i hi ↦ ?_)
  exact ⟨not_lt.1 fun h ↦ hi (t.isZero_cohomology_obj_of_isGE X a i h),
    not_lt.1 fun h ↦ hi (t.isZero_cohomology_obj_of_isLE X b i h)⟩

end CategoryTheory.Triangulated.TStructure
