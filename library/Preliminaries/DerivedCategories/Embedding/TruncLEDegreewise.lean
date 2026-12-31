/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/Embedding/TruncLEDegreewise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.TruncLE

/-!
# The canonical truncation maps in one degree

The canonical maps `K ⟶ K.truncGE e` and `K.truncLE e ⟶ K` are isomorphisms in each degree in the
image of `e` that is not a boundary degree, for every complex `K`.

## Main results

* `HomologicalComplex.isIso_πTruncGE_f`, `HomologicalComplex.isIso_ιTruncLE_f`: the statement above.
* `CochainComplex.isIso_ιTruncLE_f_of_lt`: for a cochain complex, `K.truncLE n ⟶ K` is an
  isomorphism below degree `n`.
-/

@[expose] public section

open CategoryTheory Category Limits ZeroObject ComplexShape

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  (K : HomologicalComplex C c') [∀ i', K.HasHomology i']

/-- The projection `K ⟶ K.truncGE e` is an isomorphism in the degree `e.f i`, if `i` is not a
boundary degree. -/
lemma isIso_πTruncGE_f (e : c.Embedding c') [e.IsTruncGE] {i : ι} {i' : ι'}
    (hi' : e.f i = i') (hi : ¬ e.BoundaryGE i) :
    IsIso ((K.πTruncGE e).f i') := by
  change IsIso ((e.liftExtend (K.restrictionToTruncGE' e)
    (K.restrictionToTruncGE'_hasLift e)).f i')
  rw [e.isIso_liftExtend_f_iff _ _ hi']
  exact K.isIso_restrictionToTruncGE' e i hi

/-- The inclusion `K.truncLE e ⟶ K` is an isomorphism in the degree `e.f i`, if `i` is not a
boundary degree. -/
lemma isIso_ιTruncLE_f (e : c.Embedding c') [e.IsTruncLE] {i : ι} {i' : ι'}
    (hi' : e.f i = i') (hi : ¬ e.BoundaryLE i) :
    IsIso ((K.ιTruncLE e).f i') := by
  have := K.op.isIso_πTruncGE_f e.op hi'
    (by simpa only [Embedding.op_boundaryGE_iff] using hi)
  exact inferInstanceAs (IsIso ((K.op.πTruncGE e.op).f i').unop)

end HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  (K : CochainComplex C ℤ) [∀ i, K.HasHomology i]

/-- For a cochain complex `K` the inclusion `K.truncLE n ⟶ K` is an isomorphism in the degrees
`i < n`. -/
lemma isIso_ιTruncLE_f_of_lt (n i : ℤ) (hi : i < n) : IsIso ((K.ιTruncLE n).f i) := by
  have hf : (embeddingUpIntLE n).f (n - i).natAbs = i := by
    change n - ((n - i).natAbs : ℤ) = i
    lia
  have hb : ¬ (embeddingUpIntLE n).BoundaryLE (n - i).natAbs := by
    rw [boundaryLE_embeddingUpIntLE_iff]
    lia
  exact K.isIso_ιTruncLE_f (embeddingUpIntLE n) hf hb

/-- For a cochain complex `K` the inclusion `K.truncLE n ⟶ K` is an epimorphism in the degrees
`i < n`. -/
lemma epi_ιTruncLE_f_of_lt (n i : ℤ) (hi : i < n) : Epi ((K.ιTruncLE n).f i) :=
  have := K.isIso_ιTruncLE_f_of_lt n i hi
  inferInstance

end CochainComplex

end
