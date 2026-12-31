/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The family of the transforms of points under translations

## Main definitions

* `DCAG.FieldKernels.pointInclusion`: the inclusion of the fibre over a rational point.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace DCAG.FieldKernels

variable {k : Type u} [Field k]

/-- The inclusion $Y \to Z \times_k Y$ of the fibre over a rational point $z$ of $Z$. -/
def pointInclusion {Z : Over (Spec (.of k))} (z : 𝟙_ (Over (Spec (.of k))) ⟶ Z)
    {Y : Scheme.{u}} (b : Y ⟶ Spec (.of k)) : Y ⟶ pullback Z.hom b :=
  pullback.lift (b ≫ z.left) (𝟙 Y) (by
    rw [Category.assoc, Over.w z]
    exact (Category.comp_id b).trans (Category.id_comp b).symm)

end DCAG.FieldKernels
