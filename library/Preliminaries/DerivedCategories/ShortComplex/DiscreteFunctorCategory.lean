/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ShortComplex/DiscreteFunctorCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Exact short complexes of functors on a discrete category

## Main results

* `CategoryTheory.ShortComplex.exact_of_app_discrete`: a short complex of functors from a discrete
  category to an abelian category is exact if it is exact at each object.
-/

@[expose] public section

namespace CategoryTheory

open Limits

namespace ShortComplex

/-- A short complex of functors from a discrete category to an abelian category is exact if its
value at each object is exact. -/
lemma exact_of_app_discrete {α : Type*} {D : Type*} [Category* D] [Abelian D]
    (S : ShortComplex (Discrete α ⥤ D))
    (h : ∀ x, (S.map ((evaluation (Discrete α) D).obj x)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun x ↦ ?_
  exact ((ShortComplex.exact_iff_isZero_homology _).1 (h x)).of_iso
    (S.mapHomologyIso ((evaluation (Discrete α) D).obj x)).symm

end ShortComplex

end CategoryTheory

end
