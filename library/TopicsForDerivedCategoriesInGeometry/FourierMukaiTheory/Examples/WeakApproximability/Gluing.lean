/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.WeakApproximability.ZeroSubcategory
import TriangulatedCategories.WeakApproximability.GluingNonVacuity

/-!
# Gluing of weak approximability: the trivial recollement

The gluing setup `DCAG.WeakApproximability.GluingSetup` ([LP26, Setup 4.4]) is a recollement
`D_Z → D → D_U` with weakly approximable outer terms, a compact generator `G'` of `D` with
`Hom(G', G'[n]) = 0` for `n ≫ 0`, a compact generator of `D_U`, and `t`-structures and weak
approximation data that fit to them.  It exists for the trivial recollement of a zero category.

## Main results

* `DCAG.Examples.nonempty_gluingSetup_zeroSub`: the gluing setup for the trivial recollement.

## References

* [LP26] Setup 4.4.
-/

public section

universe v u

namespace DCAG.Examples

open DCAG.WeakApproximability
open DCAG.WeakApproximability.NonVacuity
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject

/-- For any triangulated `C` there is a gluing setup (`GluingSetup`, [LP26, Setup 4.4]) for
the trivial recollement `0 → ZeroSubcategory C → ZeroSubcategory C` with `G' = G_U = 0`, `m = 0`,
the trivial `t`-structures and `A = 1`. -/
theorem nonempty_gluingSetup_zeroSub (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [CategoryTheory.IsTriangulated C] :
    Nonempty (GluingSetup (ZeroSubcategory (ZeroSubcategory C)) (ZeroSubcategory C)
      (ZeroSubcategory C)) := by
  let O : ZeroSubcategory C := ⟨0, isZero_zero C⟩
  exact ⟨
    { R := trivialRecollement (ZeroSubcategory C)
      tD := ZeroSubcategory.tStructure C
      tZ := ZeroSubcategory.tStructure (ZeroSubcategory C)
      tU := ZeroSubcategory.tStructure C
      GU := O
      G' := O
      G'_compact := isCompactAb_of_isZero (ZeroSubcategory.isZero O)
      G'_isZeroDetecting := fun {E} _ ↦ ZeroSubcategory.isZero E
      G'_eventual := ⟨0, fun _ _ _ ↦ (ZeroSubcategory.isZero O).eq_of_src _ _⟩
      m := 0
      jStar_G'_mem := trivial
      tZ_compactlyGenerated := le_zero_eq_coprod _ _
      tU_compactlyGenerated := le_zero_eq_coprod _ _
      tD_glued := (eq_top_iff.2 fun _ _ ↦ ⟨trivial, trivial⟩).symm
      A := 1
      approxZ := ZeroSubcategory.isWeakApproximationData _ _
      approxU := ZeroSubcategory.isWeakApproximationData _ _
      G_hom_vanishing := fun _ _ ↦ (ZeroSubcategory.isZero _).eq_of_src _ _ }⟩

end DCAG.Examples
