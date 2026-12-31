/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/ProjectiveHomologySplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle

/-!
# The cohomology of an object in one degree of the bounded below derived category

## Main results

* `DerivedCategory.Plus.isZero_homologyFunctor_singleFunctor_obj`: `Hⁿ(X[-q]) = 0` for `n ≠ q`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

universe w v u

namespace DerivedCategory.Plus

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- In the bounded below derived category, `Hⁿ(X[-q]) = 0` for `n ≠ q`. -/
theorem isZero_homologyFunctor_singleFunctor_obj (X : C) {n q : ℤ} (h : n ≠ q) :
    IsZero ((homologyFunctor C n).obj ((singleFunctor C q).obj X)) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact isZero_homology_of_isGE _ q n h
  · exact isZero_homology_of_isLE _ q n h

end DerivedCategory.Plus
