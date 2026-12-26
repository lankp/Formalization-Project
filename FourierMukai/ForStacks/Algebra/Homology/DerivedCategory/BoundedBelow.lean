/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategory

/-!
# Cohomologically bounded below objects and the canonical t-structure

## Main results

* `DerivedCategoryB.plus_of_isBoundedBelow`: a cohomologically bounded below object of the
  derived category of an abelian category lies in $D^+$ for the canonical t-structure.

## Tags

derived category, t-structure, bounded below
-/

public section

open CategoryTheory

namespace DerivedCategoryB

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- A cohomologically bounded below object of the derived category $D(C)$ of an abelian
category lies in $D^+(C)$ for the canonical t-structure. -/
theorem plus_of_isBoundedBelow {K : DerivedCategory C}
    (hK : DerivedCategoryB.IsBoundedBelow K) : (DerivedCategory.TStructure.t).plus K := by
  obtain ⟨b, hb⟩ := hK
  exact ⟨b, (DerivedCategory.isGE_iff K b).mpr hb⟩

end DerivedCategoryB
