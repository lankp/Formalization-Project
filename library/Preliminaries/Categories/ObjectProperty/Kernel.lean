/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Closure properties of the kernel of a functor

The objects that a functor sends to zero are closed under retracts and under the colimits that the
functor preserves.

## Main results

* `CategoryTheory.Functor.instIsStableUnderRetractsKernel`
* `CategoryTheory.Functor.instIsClosedUnderColimitsOfShapeKernel`

## Tags

kernel of a functor, object property
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

/-- The kernel of a functor is closed under retracts. -/
instance instIsStableUnderRetractsKernel [HasZeroMorphisms D] :
    F.kernel.IsStableUnderRetracts where
  of_retract r hY := (IsZero.iff_id_eq_zero _).2 (by
    rw [← F.map_id, ← r.retract, F.map_comp, IsZero.eq_of_tgt hY (F.map r.i) 0, zero_comp])

/-- The kernel of a functor is closed under the colimits that the functor preserves. -/
instance instIsClosedUnderColimitsOfShapeKernel [HasZeroMorphisms D] {J : Type*} [Category* J]
    [PreservesColimitsOfShape J F] : F.kernel.IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨h⟩
    exact (IsZero.iff_id_eq_zero _).2 ((isColimitOfPreserves F h.isColimit).hom_ext fun j ↦
      IsZero.eq_of_src (h.prop_diag_obj j) _ _)

end CategoryTheory.Functor
