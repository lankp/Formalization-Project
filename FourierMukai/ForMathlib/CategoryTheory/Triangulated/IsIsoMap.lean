/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Triangulated functors with the same kernel invert the same morphisms

A triangulated functor inverts a morphism if and only if it sends its cone to zero.

## Main results

* `CategoryTheory.Functor.isIso_map_iff_of_isZero_iff`: two triangulated functors that send the same
  objects to zero invert the same morphisms.

## Tags

triangulated functor, cone, kernel
-/

public section

namespace CategoryTheory.Functor

open Limits Pretriangulated

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Preadditive C] [Preadditive D]
  [Preadditive E] [HasZeroObject C] [HasZeroObject D] [HasZeroObject E] [HasShift C ℤ]
  [HasShift D ℤ] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated C] [Pretriangulated D] [Pretriangulated E]

/-- Two triangulated functors that send the same objects to zero invert the same morphisms. -/
theorem isIso_map_iff_of_isZero_iff (F : C ⥤ D) (G : C ⥤ E) [F.CommShift ℤ] [G.CommShift ℤ]
    [F.IsTriangulated] [G.IsTriangulated] (h : ∀ K, IsZero (F.obj K) ↔ IsZero (G.obj K))
    {K L : C} (f : K ⟶ L) : IsIso (F.map f) ↔ IsIso (G.map f) := by
  obtain ⟨M, a, b, hT⟩ := distinguished_cocone_triangle f
  exact ((F.mapTriangle.obj _).isZero₃_iff_isIso₁ (F.map_distinguished _ hT)).symm.trans
    ((h M).trans ((G.mapTriangle.obj _).isZero₃_iff_isIso₁ (G.map_distinguished _ hT)))

end CategoryTheory.Functor
