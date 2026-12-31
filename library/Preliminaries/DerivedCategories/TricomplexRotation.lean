/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/TricomplexRotation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex

/-!
# Exchanging the two directions of a bicomplex

The functor `HomologicalComplex₂.flipFunctor` is additive.
-/

@[expose] public section

open CategoryTheory Category Limits

namespace HomologicalComplex₂

variable (C : Type*) [Category* C] [Preadditive C] {I₁ I₂ : Type*}
  (c₁ : ComplexShape I₁) (c₂ : ComplexShape I₂)

/-- Exchanging the two directions of a bicomplex is an additive functor. -/
instance flipFunctor_additive : (flipFunctor C c₁ c₂).Additive where
  map_add := by intros; ext; rfl

end HomologicalComplex₂

end
