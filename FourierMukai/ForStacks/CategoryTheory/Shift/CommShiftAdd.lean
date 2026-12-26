/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegreeExtNaturality

/-!
# Commutation with a sum of shifts

For a functor `F` that commutes with shifts, the commutation with the shift by `c = a + b` is
determined by those with the shifts by `a` and `b`.  This file records the form of this statement
that starts from `F(X⟦a⟧⟦b⟧)`.

## Main results

* `CategoryTheory.Functor.map_shiftFunctorAdd'_inv_app_comp_commShiftIso_hom_app`.
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddMonoid A] [HasShift C A]
  [HasShift D A] (F : C ⥤ D) [F.CommShift A]

/-- The comparison of `F(X⟦c⟧)` with `F(X)⟦c⟧` for `c = a + b`, read from `F(X⟦a⟧⟦b⟧)`, is the
composite of the comparisons for `b` and `a` (a form of AxiomMath's
`CategoryTheory.Functor.commShiftIso_inv_app_map_shiftFunctorAdd'_inv_app`). -/
@[reassoc]
lemma map_shiftFunctorAdd'_inv_app_comp_commShiftIso_hom_app (a b c : A) (h : a + b = c) (X : C) :
    F.map ((shiftFunctorAdd' C a b c h).inv.app X) ≫ (F.commShiftIso c).hom.app X =
      (F.commShiftIso b).hom.app (X⟦a⟧) ≫ ((F.commShiftIso a).hom.app X)⟦b⟧' ≫
        (shiftFunctorAdd' D a b c h).inv.app (F.obj X) := by
  rw [← F.commShiftIso_inv_app_map_shiftFunctorAdd'_inv_app h X, Iso.hom_inv_id_app_assoc]

end CategoryTheory.Functor
