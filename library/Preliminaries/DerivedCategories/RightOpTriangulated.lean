/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/RightOpTriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
public import Mathlib.CategoryTheory.Triangulated.Opposite.OpOp

/-!
# Contravariant triangulated functors as functors to the opposite category

Let `F : Cᵒᵖ ⥤ D` be a functor of categories with a shift by `ℤ`. Then `F.rightOp : C ⥤ Dᵒᵖ`
commutes with the shifts if `F` does, and is triangulated if `F` is.

## Main definitions

* `CategoryTheory.Pretriangulated.Opposite.rightOpIsoOpOpComp`: `F.rightOp ≅ opOp C ⋙ F.op`.
* `CategoryTheory.Pretriangulated.Opposite.commShiftRightOp`: the compatibility of `F.rightOp` with
  the shifts.

## Main results

* `CategoryTheory.Pretriangulated.Opposite.isTriangulated_rightOp`: `F.rightOp` is triangulated if
  `F` is.
-/

@[expose] public section

namespace CategoryTheory.Pretriangulated.Opposite

open Limits

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
  (F : Cᵒᵖ ⥤ D)

/-- The functor `F.rightOp` is the composite of `C ⥤ Cᵒᵖᵒᵖ` and `F.op`. -/
def rightOpIsoOpOpComp : F.rightOp ≅ opOp C ⋙ F.op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)

variable [F.CommShift ℤ]

/-- If `F` commutes with the shifts, then so does `F.rightOp`. -/
noncomputable scoped instance commShiftRightOp : F.rightOp.CommShift ℤ :=
  Functor.CommShift.ofIso (rightOpIsoOpOpComp F).symm ℤ

/-- The isomorphism `rightOpIsoOpOpComp` is compatible with the shifts. -/
noncomputable scoped instance commShift_rightOpIsoOpOpComp_hom :
    NatTrans.CommShift (rightOpIsoOpOpComp F).symm.hom ℤ :=
  Functor.CommShift.ofIso_compatibility (rightOpIsoOpOpComp F).symm ℤ

/-- If `F` is triangulated, then so is `F.rightOp`. -/
scoped instance isTriangulated_rightOp [Preadditive C] [HasZeroObject C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [Preadditive D] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [F.IsTriangulated] : F.rightOp.IsTriangulated :=
  Functor.isTriangulated_of_iso (rightOpIsoOpOpComp F).symm

end CategoryTheory.Pretriangulated.Opposite
