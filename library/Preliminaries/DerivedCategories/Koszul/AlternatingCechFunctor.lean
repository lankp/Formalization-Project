/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/Koszul/AlternatingCechFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.DerivedCategories.TricomplexRotation
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingComplexFunctor

/-!
# The category of abelian presheaves on a topological space

## Main definitions

* `DCAG.Cech.instPreadditiveTopCatPresheafAddCommGrpCat`: the category of abelian presheaves on a
  topological space is preadditive.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u w

namespace DCAG.Cech

/-- The category of abelian presheaves on a topological space is preadditive. -/
instance instPreadditiveTopCatPresheafAddCommGrpCat {X : TopCat.{u}} :
    Preadditive (TopCat.Presheaf AddCommGrpCat.{w} X) :=
  inferInstanceAs (Preadditive ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{w}))

end DCAG.Cech
