/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniDistinguishedBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings.
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Extension of a linearly independent family to a basis

## Main results

* `Module.Basis.exists_sumExtend`: a linearly independent family extends to a basis indexed by a
  sum.
-/

public section

universe w

/-- A linearly independent family `v : ι → V` extends to a basis of `V` indexed by `ι ⊕ T`, for
some type `T`, whose value at `Sum.inl i` is `v i`. -/
theorem Module.Basis.exists_sumExtend {ι K : Type*} {V : Type w} [DivisionRing K]
    [AddCommGroup V] [Module K V] {v : ι → V} (hv : LinearIndependent K v) :
    ∃ (T : Type w) (W : Module.Basis (ι ⊕ T) K V), ∀ i, W (Sum.inl i) = v i := by
  classical
  refine ⟨_, (Module.Basis.extend hv.linearIndepOn_id).reindex
    (((Equiv.ofInjective v hv.injective).sumCongr (Equiv.refl _)).trans
      (Equiv.Set.sumDiffSubset (Module.Basis.subset_extend hv.linearIndepOn_id))).symm, fun i ↦ ?_⟩
  simp [Module.Basis.coe_reindex, Equiv.Set.sumDiffSubset_apply_inl, Set.inclusion]
