/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedHomologyLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.HomologyFunctorLinear

/-!
# The cohomology functors of a derived category are linear

## Main results

* `DerivedCategory.homologyFunctor_linear`: if `C` is `R`-linear, then so are the functors
  `H^n : D(C) ⥤ C`.
-/

@[expose] public section

open CategoryTheory

namespace DerivedCategory

/-- If `C` is `R`-linear, then so are the cohomology functors `H^q : D(C) ⥤ C`. -/
instance homologyFunctor_linear {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (R : Type*) [Ring R] [Linear R C] (q : ℤ) : Functor.Linear R (homologyFunctor C q) :=
  (Localization.functor_linear_iff Q (HomologicalComplex.quasiIso C (.up ℤ)) R
    (Q ⋙ homologyFunctor C q) (homologyFunctor C q)).mp
      (Functor.linear_of_iso R (homologyFunctorFactors C q).symm)

end DerivedCategory

end
