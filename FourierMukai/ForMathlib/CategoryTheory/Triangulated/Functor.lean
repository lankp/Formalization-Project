/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Shift.CommShift
public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Triangulated functors and the shift by one

A functor `F` with an isomorphism `ξ : F(X⟦1⟧) ≅ F(X)⟦1⟧`, natural in `X`, commutes with the shifts
by `ℤ` (`CategoryTheory.Functor.CommShift.ofOne`).  It is triangulated for this structure if and
only if it sends distinguished triangles to distinguished triangles, where the third morphism of the
image is formed with `ξ`.

## Main results

* `CategoryTheory.Functor.isTriangulated_ofOne_iff`: the characterization.

## Tags

triangulated functor, shift
-/

public section

namespace CategoryTheory.Functor

open Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] {F : C ⥤ D}

/-- **Triangulated functors by the shift by one**: a functor `F` with a natural isomorphism
`ξ : F(X⟦1⟧) ≅ F(X)⟦1⟧` is triangulated if and only if the image of every distinguished triangle
`(f, g, h)`, that is `(F f, F g, ξ ∘ F h)`, is distinguished. -/
theorem isTriangulated_ofOne_iff
    (ξ : shiftFunctor C (1 : ℤ) ⋙ F ≅ F ⋙ shiftFunctor D (1 : ℤ)) :
    letI := CommShift.ofOne ξ
    F.IsTriangulated ↔ ∀ T ∈ distTriang C,
      Triangle.mk (F.map T.mor₁) (F.map T.mor₂) (F.map T.mor₃ ≫ ξ.hom.app T.obj₁) ∈
        distTriang D := by
  let := CommShift.ofOne ξ
  have hξ : F.commShiftIso (1 : ℤ) = ξ := CommShift.ofOne_commShiftIso_one ξ
  have h (T : Triangle C) : F.mapTriangle.obj T =
      Triangle.mk (F.map T.mor₁) (F.map T.mor₂) (F.map T.mor₃ ≫ ξ.hom.app T.obj₁) := by
    rw [← hξ, mapTriangle_obj]
  exact ⟨fun _ T hT ↦ h T ▸ F.map_distinguished T hT, fun H ↦ ⟨fun T hT ↦ h T ▸ H T hT⟩⟩

end CategoryTheory.Functor
