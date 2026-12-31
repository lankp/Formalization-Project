/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechDerived/CechIsTheDerivedFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# The alternating coface map complex is an additive functor

## Main results

* `AlgebraicTopology.alternatingCofaceMapComplex_additive`: the functor which sends a cosimplicial
  object to its alternating coface map complex is additive.
-/

public section

open CategoryTheory

namespace AlgebraicTopology

/-- The functor from cosimplicial objects to cochain complexes is additive. -/
instance alternatingCofaceMapComplex_additive (C : Type*) [Category* C] [Preadditive C] :
    (alternatingCofaceMapComplex C).Additive where
  map_add {_ _ _ _} := by
    ext n
    rfl

end AlgebraicTopology

end
