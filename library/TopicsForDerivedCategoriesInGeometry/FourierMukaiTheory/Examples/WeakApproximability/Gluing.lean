/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.WeakApproximability.GluingNonVacuity

/-!
# Gluing of weak approximability: the trivial recollement

The hypotheses of the gluing statement for weakly approximable triangulated categories hold for the
recollement of a triangulated category with the zero subcategory.

## Main results

* `DCAG.Examples.nonempty_gluingSetup_zeroSub`: non-vacuity of Setup 4.4.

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

/-- **Non-vacuity of Setup 4.4.**  For any triangulated `C`, Setup 4.4 (`GluingSetup`) holds for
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
