/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicTopology/ConstantCofaceMapComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# Additivity of the constant cosimplicial object
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicTopology

variable {C : Type u} [Category.{v} C]

section Preadditive

variable [Preadditive C]

/-- The functor of constant cosimplicial objects is additive. -/
public instance cosimplicialObjectConstAdditive :
    (CosimplicialObject.const C).Additive where
  map_add := by intros; ext; simp

end Preadditive

end AlgebraicTopology

end
