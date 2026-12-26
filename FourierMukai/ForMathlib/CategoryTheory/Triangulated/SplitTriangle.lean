/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Triangulated functors on a short exact sequence with zero or invertible first morphism

Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence of an abelian category and `F` a triangulated
functor on its derived category.  If `F` inverts `X₁ ⟶ X₂`, then `F(X₃)` is zero, and if `F` kills
`X₁ ⟶ X₂`, then `F(X₃) ≅ F(X₂) ⊞ F(X₁)⟦1⟧`.  For example, let `F` be the derived extension of
scalars along `R ⟶ k`, and `r` regular on a module `M`: then `F(M ⧸ r M)` is zero when `r` is
invertible in `k`, and `(k ⊗ᴸ M) ⊞ (k ⊗ᴸ M)⟦1⟧` when `r` vanishes in `k`.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.isZero_map_single_X₃_of_isIso`: if `F` inverts `S.f`,
  then `F` kills `S.X₃`.
* `CategoryTheory.ShortComplex.ShortExact.nonempty_map_single_X₃_iso_of_eq_zero`: if `F` kills
  the morphism `S.f`, then `F(S.X₃) ≅ F(S.X₂) ⊞ F(S.X₁)⟦1⟧`.
-/

public section

universe w v u

open CategoryTheory.Limits

namespace CategoryTheory

namespace ShortComplex.ShortExact

open DerivedCategory Pretriangulated

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {S : ShortComplex C} (hS : S.ShortExact) (F : DerivedCategory C ⥤ D) [F.CommShift ℤ]
  [F.IsTriangulated]

include hS

/-- If a triangulated functor `F` on the derived category inverts the monomorphism `S.f` of a
short exact sequence `S`, then it kills the cokernel `S.X₃`. -/
theorem isZero_map_single_X₃_of_isIso
    (h : IsIso (F.map ((singleFunctor C 0).map S.f))) :
    IsZero (F.obj ((singleFunctor C 0).obj S.X₃)) :=
  (Triangle.isZero₃_iff_isIso₁ _
    (F.map_distinguished _ hS.singleTriangle_distinguished)).2 h

/-- If a triangulated functor `F` on the derived category kills the monomorphism `S.f` of a short
exact sequence `S`, then `F(S.X₃) ≅ F(S.X₂) ⊞ F(S.X₁)⟦1⟧`. -/
theorem nonempty_map_single_X₃_iso_of_eq_zero
    (h : F.map ((singleFunctor C 0).map S.f) = 0) :
    Nonempty (F.obj ((singleFunctor C 0).obj S.X₃) ≅
      F.obj ((singleFunctor C 0).obj S.X₂) ⊞ (F.obj ((singleFunctor C 0).obj S.X₁))⟦(1 : ℤ)⟧) := by
  obtain ⟨e, -, -⟩ := exists_iso_binaryBiproduct_of_distTriang _
    (rot_of_distTriang _ (F.map_distinguished _ hS.singleTriangle_distinguished))
    (neg_eq_zero.2 ((congrArg (shiftFunctor D (1 : ℤ)).map h).trans (Functor.map_zero _ _ _)))
  exact ⟨e⟩

end ShortComplex.ShortExact

end CategoryTheory
