/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/RingTheory/Flat/FaithfullyFlat/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; the docstrings.
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Common extensions of two fields

## Main results

* `exists_common_extension`: two extensions of a field embed into a third.

## References

* [Stacks Project, Tag 0H7K](https://stacks.math.columbia.edu/tag/0H7K)
-/

@[expose] public section

universe u v w

open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Two algebras `E` and `F` over `K` with `E ⊗[K] F ≠ 0`, for instance two field extensions of a
field `K`, have maps of `K`-algebras to a common field `M`. -/
@[stacks 0H7K]
theorem exists_common_extension (K : Type u) (E : Type v) (F : Type w) [CommSemiring K]
    [CommRing E] [CommSemiring F] [Algebra K E] [Algebra K F] [Nontrivial (E ⊗[K] F)] :
    ∃ (M : Type (max v w)) (_ : Field M) (_ : Algebra K M) (_ : Algebra E M) (_ : Algebra F M),
    IsScalarTower K E M ∧ IsScalarTower K F M := by
  let ⟨m, _⟩ := Ideal.exists_maximal (E ⊗[K] F)
  refine ⟨E ⊗[K] F ⧸ m, Ideal.Quotient.field m, ?_, ?_, ?_, ?_, ?_⟩ <;> infer_instance
