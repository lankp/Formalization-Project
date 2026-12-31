/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Fibres/DimensionSemicontinuity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison

/-!
# Bounds for the dimension of a fibre

The dimension of a scheme is its dimension as an algebraic space. The dimension of a fibre is at
most `n` if and only if the relative dimension is at every point of the fibre.

## References

* [Stacks Project, Tag 0D4M](https://stacks.math.columbia.edu/tag/0D4M)
* [Stacks Project, Tag 0D4P](https://stacks.math.columbia.edu/tag/0D4P)
* [Stacks Project, Tag 0D4Q](https://stacks.math.columbia.edu/tag/0D4Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The dimension of the algebraic space given by a scheme is the Krull dimension of the scheme. -/
theorem dimension_yoneda_eq_topologicalKrullDim (U : BigFppfOver B S hS) :
    dimension B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U) =
      topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) := by
  classical
  let X := (BigFppfOver.toScheme B S hS).obj U
  have hdim : topologicalKrullDim X = ⨆ x : X, topologicalKrullDimAt X x := by
    exact
      TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt X
  have hchart (p : FieldValuedPoint B S hS (yoneda.obj U)) :
      dimensionAtPoint B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)
        (p.class B S hS (yoneda.obj U)) = topologicalKrullDimAt X (schemePoint B S hS U p) :=
    dimensionAtPoint_eq_of_etale_chart B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)
      _ U (𝟙 (yoneda.obj U)) (presheaf_etale_id B S hS U) p rfl
  rw [dimension, hdim]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun x ↦ ?_)
  · obtain ⟨p, rfl⟩ := Quot.exists_rep x
    rw [hchart p]
    exact le_iSup (fun z : X ↦ topologicalKrullDimAt X z) (schemePoint B S hS U p)
  · rw [← schemePointRepresentative_point B S hS U x, ← hchart]
    exact le_iSup (fun y : points B S hS (yoneda.obj U) ↦
      dimensionAtPoint B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U) y) _

/-- The dimension of the fibre of `f` over `y` is at most the natural number `n` if and only if `f`
has relative dimension at most `n` at every point over `y`. -/
theorem fiberDimension_le_iff {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (y : points B S hS Y) (n : ℕ) :
    fiberDimension B S hS f y ≤ (n : WithBot ℕ∞) ↔
      ∀ x : points B S hS X, pointsMap B S hS X f x = y →
        ∃ e : ℕ∞, HasRelativeDimensionAt e B S hS f x ∧ (e : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
  rw [fiberDimension, sInf_le_iff_of_not_isPredPrelimit]
  · refine ⟨fun ⟨d, hd, hdn⟩ x hx ↦ ?_, fun h ↦ ⟨(n : WithBot ℕ∞), h, le_rfl⟩⟩
    obtain ⟨e, he, hed⟩ := hd x hx
    exact ⟨e, he, hed.trans hdn⟩
  · refine Order.not_isPredPrelimit_iff.2 ⟨((SuccOrder.succ (n : ℕ∞)) : WithBot ℕ∞), ?_⟩
    exact WithBot.coe_covBy_coe.mpr (Order.covBy_succ_of_not_isMax (by simp))

end AlgebraicGeometry.Space

end
