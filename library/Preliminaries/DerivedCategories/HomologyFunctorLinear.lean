/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomologyFunctorLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# The homology functor of complexes is linear

## Main results

* `HomologicalComplex.homologyFunctor_linear`: in an `R`-linear category the homology functor in
  each degree is `R`-linear.
* `HomologicalComplex.homologyMap_smul_id_of_linear`: a scalar acts on a complex and on its homology
  in the same way.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [Preadditive C]
  [CategoryTheory.Linear R C] {ι : Type*} (c : ComplexShape ι)

/-- The homology functor in a given degree is `R`-linear. -/
instance homologyFunctor_linear [CategoryWithHomology C] (n : ι) :
    Functor.Linear R (homologyFunctor C c n) where
  map_smul f r := ShortComplex.homologyMap_smul ((shortComplexFunctor C c n).map f) r

/-- The map that `r • 𝟙 K` induces on homology is multiplication by `r`. -/
lemma homologyMap_smul_id_of_linear {c : ComplexShape ι} (K : HomologicalComplex C c)
    (n : ι) [K.HasHomology n] (r : R) : homologyMap (r • 𝟙 K) n = r • 𝟙 (K.homology n) :=
  (ShortComplex.homologyMap_smul ((shortComplexFunctor C c n).map (𝟙 K)) r).trans
    (congrArg (r • ·) (homologyMap_id K n))

end HomologicalComplex

end
