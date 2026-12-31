/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/LocalizationTriangle/CechExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# Extension of a complex along an embedding of shapes is linear

Let `e` be an embedding of the shape `c` in the shape `c'`. The extension of morphisms of complexes
from `c` to `c'` is linear.

## Main results

* `HomologicalComplex.extendMap_smul`: the statement above.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

/-- The extension of a morphism of complexes along an embedding of shapes is linear in the morphism.
-/
theorem extendMap_smul {R C : Type*} [Ring R] [Category* C] [Preadditive C] [HasZeroObject C]
    [Linear R C] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    {K L : HomologicalComplex C c} (a : R) (φ : K ⟶ L) (e : c.Embedding c') :
    extendMap (a • φ) e = a • extendMap φ e := by
  ext i'
  rcases Classical.em (∃ i, e.f i = i') with ⟨i, hi⟩ | hi'
  · simp [extendMap_f _ e hi, smul_f_apply]
  · exact (K.isZero_extend_X e i' (fun i hi ↦ hi' ⟨i, hi⟩)).eq_of_src _ _

end HomologicalComplex
