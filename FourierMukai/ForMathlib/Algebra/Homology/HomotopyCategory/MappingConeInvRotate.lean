/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The inversely rotated triangle of a mapping cone

Let `φ : F ⟶ G` be a morphism of cochain complexes.  Mathlib's triangle
`F ⟶ G ⟶ cone φ ⟶ F⟦1⟧` has minus the projection as its third morphism.  Inverse rotation changes
the sign once more, so the first morphism `(cone φ)⟦-1⟧ ⟶ F` of the inversely rotated triangle is
the projection onto `F`, without a sign.

## Main results

* `CochainComplex.mappingCone.triangle_invRotate_mor₁_f`: that morphism is the projection.
* `DerivedCategory.mapTriangle_invRotate_mor₁`: the same morphism in the derived category.

## Tags

mapping cone, triangle, rotation
-/

public section

open CategoryTheory Limits Pretriangulated CochainComplex.HomComplex

namespace CochainComplex.mappingCone

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {F G : CochainComplex C ℤ} (φ : F ⟶ G)

/-- The first morphism `(cone φ)⟦-1⟧ ⟶ F` of the inversely rotated triangle of a mapping cone is the
projection onto `F`, without a sign. -/
theorem triangle_invRotate_mor₁_f (n m : ℤ) (h : n + -1 = m) :
    (triangle φ).invRotate.mor₁.f n =
      ((mappingCone φ).shiftFunctorObjXIso (-1) n m h.symm).hom ≫
        (fst φ).1.v m n (by lia) := by
  subst h
  have h := Cochain.rightShift_v (fst φ).1 1 0 (zero_add 1) (n + -1) (n + -1) (add_zero _) n
    (by lia)
  have h' : ((mappingCone φ).shiftFunctorObjXIso (-1) n (n + -1) rfl).hom ≫
      (fst φ).1.v (n + -1) n (by lia) = (triangle φ).invRotate.mor₁.f n := by
    simp [triangle, h, shiftFunctorCompIsoId, shiftFunctorAdd'_inv_app_f',
      shiftFunctorZero_hom_app_f]
  exact h'.symm

end CochainComplex.mappingCone

namespace DerivedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The localization functor maps the first morphism of the inversely rotated triangle to that of
the inversely rotated image. -/
theorem mapTriangle_invRotate_mor₁ (T : Triangle (CochainComplex C ℤ)) :
    (Q.mapTriangle.obj T).invRotate.mor₁ =
      (Q.commShiftIso (-1 : ℤ)).inv.app T.obj₃ ≫ Q.map T.invRotate.mor₁ := by
  exact (Category.comp_id _).symm.trans ((Q (C := C)).mapTriangleInvRotateIso.hom.app T).comm₁

end DerivedCategory
