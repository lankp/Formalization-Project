/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Limits

/-!
# Limits of affine schemes

A cone of affine schemes is a limit cone if the rings of global functions form a colimit cocone.

## Main results

* `AlgebraicGeometry.Scheme.nonempty_isLimit_of_isColimit_Γ`.

## Tags

affine scheme, limit
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

universe u

/-- A cone `c` over a diagram of affine schemes, with affine vertex, is a limit cone in schemes if
the global functions on it form a colimit cocone of rings. -/
theorem nonempty_isLimit_of_isColimit_Γ {J : Type*} [Category* J] {D : Jᵒᵖ ⥤ Scheme.{u}}
    [∀ j, IsAffine (D.obj j)] (c : Cone D) [IsAffine c.pt]
    (hc : IsColimit (Scheme.Γ.mapCocone (coconeRightOpOfCone c))) : Nonempty (IsLimit c) := by
  let α : D ⟶ (D ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec := D.whiskerLeft ΓSpec.adjunction.unit
  have (j : _) : IsIso (α.app j) := IsAffine.affine
  have : IsIso α := NatIso.isIso_of_isIso_app α
  have : IsIso (ΓSpec.adjunction.unit.app c.pt) :=
    IsAffine.affine (X := c.pt)
  have h : IsLimit (Scheme.Γ.rightOp.mapCone c) := hc.op
  refine ⟨((IsLimit.postcomposeInvEquiv (asIso α) _).symm
    (isLimitOfPreserves Scheme.Spec h)).ofIsoLimit
      (Cone.ext (asIso (ΓSpec.adjunction.unit.app c.pt)).symm fun j ↦ ?_)⟩
  refine (Iso.comp_inv_eq ((asIso α).app j)).2 (Eq.trans (Category.assoc _ _ _) ?_).symm
  exact (Iso.inv_comp_eq (asIso (ΓSpec.adjunction.unit.app c.pt))).2
    (ΓSpec.adjunction.unit.naturality (c.π.app j))

end AlgebraicGeometry.Scheme
