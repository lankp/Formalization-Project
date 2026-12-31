/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Varieties.Defs.Dimension.Formula
public import SchemeTheory.Varieties.Defs.Dimension.ResidueField
import SchemeTheory.Varieties.Defs.Dimension.Trdeg

/-!
# The dimension of a scheme covered by subschemes

## Main results

* `AlgebraicGeometry.topologicalKrullDim_le_of_forall_exists_surjectiveOnStalks`: a scheme
  locally of finite type over a field which is covered by immersed schemes of dimension at most $d$
  has dimension at most $d$.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Let $X$ be a scheme locally of finite type over a field. If each point of $X$ lies in the image
of an immersion of a scheme of dimension at most $d$, then $\dim X \leq d$. -/
theorem topologicalKrullDim_le_of_forall_exists_surjectiveOnStalks {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {d : WithBot ℕ∞}
    (h : ∀ x : X, ∃ (Z : Scheme.{u}) (g : Z ⟶ X), SurjectiveOnStalks g ∧ LocallyOfFiniteType g ∧
      topologicalKrullDim Z ≤ d ∧ x ∈ Set.range g) :
    topologicalKrullDim X ≤ d := by
  rw [topologicalKrullDim_eq_iSup_trdeg_residueField k X f]
  refine iSup_le fun ⟨x, _⟩ ↦ ?_
  obtain ⟨Z, g, _, _, hd, z, rfl⟩ := h x
  refine le_trans ?_ ((topologicalKrullDimAt_le_topologicalKrullDim z).trans hd)
  rw [topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k Z (g ≫ f) z]
  dsimp only
  rw [trdeg_residueField_of_surjectiveOnStalks k f g z]
  exact le_add_of_nonneg_right ringKrullDim_nonneg_of_nontrivial

end AlgebraicGeometry
