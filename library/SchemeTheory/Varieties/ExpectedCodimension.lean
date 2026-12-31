/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.Varieties.Defs.Dimension.Formula
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen
public import SchemeTheory.Varieties.Defs.Dimension.ResidueField

/-!
# Closed subschemes of expected codimension

Let $P$ be an irreducible scheme locally of finite type over a field and $Y$ a closed subscheme.
If $\dim Y + c \leq \dim P$, the same holds for the local rings at each point of $Y$.

## Main results

* `AlgebraicGeometry.ringKrullDim_stalk_add_le_of_isClosedImmersion`

## References

* [Stacks Project, Tag 02JX](https://stacks.math.columbia.edu/tag/02JX)
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Let $g \colon Y \to P$ be a closed immersion to an irreducible scheme locally of finite type
over a field. If $\dim Y + c \leq \dim P$, then
$\dim \mathcal{O}_{Y,y} + c \leq \dim \mathcal{O}_{P,g(y)}$ for each point $y$. -/
theorem ringKrullDim_stalk_add_le_of_isClosedImmersion {k : Type u} [Field k] {P Y : Scheme.{u}}
    (f : P ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IrreducibleSpace P] (g : Y ⟶ P)
    [IsClosedImmersion g] {c : ℕ} (h : topologicalKrullDim Y + c ≤ topologicalKrullDim P) (y : Y) :
    ringKrullDim (Y.presheaf.stalk y) + c ≤ ringKrullDim (P.presheaf.stalk (g y)) := by
  let : Algebra k (P.residueField (g y)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ P.Γevaluation (g y)).hom.toAlgebra
  have hP := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k P f (g y)
  have hY := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k Y (g ≫ f) y
  rw [← trdeg_residueField_of_surjectiveOnStalks k f g y] at hY
  obtain ⟨t, ht⟩ : ∃ t : ℕ, Cardinal.toENat (Algebra.trdeg k (P.residueField (g y))) = t := by
    have := residueField_finTrdeg k f (g y)
    exact ⟨_, (ENat.natCast_toNat (Cardinal.toENat_ne_top.2
      (trdeg_lt_aleph0 k (P.residueField (g y))))).symm⟩
  rw [ht] at hP hY
  have h₁ : (t : WithBot ℕ∞) + (ringKrullDim (Y.presheaf.stalk y) + c) ≤
      t + ringKrullDim (P.presheaf.stalk (g y)) := by
    rw [← add_assoc]
    exact (add_le_add_left (hY.symm.le.trans (topologicalKrullDimAt_le_topologicalKrullDim y))
      _).trans (h.trans ((topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k P f
        (g y)).trans hP).le)
  exact ENat.WithBot.add_le_add_natCast_left_iff.1 h₁

end AlgebraicGeometry
