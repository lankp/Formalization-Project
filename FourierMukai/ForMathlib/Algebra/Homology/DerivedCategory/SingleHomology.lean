/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Cohomology of an object placed in a single degree

## Main results

* `DerivedCategory.isZero_homology_singleFunctor_obj_of_ne`: an object of an abelian category placed
  in degree `n` has no cohomology in the other degrees.

## Tags

derived category, cohomology
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- An object placed in degree `n` has no cohomology in the other degrees.  AxiomMath has this as
`isZero_homologyFunctor_singleFunctor_obj`
(`StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveHomologySplitting`), which the modules
on Mathlib alone cannot import. -/
theorem isZero_homology_singleFunctor_obj_of_ne (X : A) {n i : ℤ} (h : n ≠ i) :
    IsZero ((homologyFunctor A i).obj ((singleFunctor A n).obj X)) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact isZero_of_isLE _ n i h
  · exact isZero_of_isGE _ n i h

end DerivedCategory
