/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Fibres/DimensionSemicontinuity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import Mathlib.Topology.Semicontinuity.Basic
public import Preliminaries.Topology.Dimension.LocalKrullDim

/-!
# Semicontinuity of the fibre dimension of a morphism of algebraic spaces

The two semicontinuity statements about the fibre-dimension function of
**Stacks 0D4P** and **Stacks 0D4Q** both reduce the question to an étale scheme chart of the
target. This file carries that reduction: the comparison of the fibre dimension of a morphism
with the fibre dimension of a chart of it, the identification of the absolute dimension of a
represented algebraic space with the Krull dimension of the representing scheme, and the
characterisation of a fibre-dimension bound as a condition on the relative dimension at each
point above the given one.

## Main results

* `AlgebraicGeometry.Space.dimension_yoneda_eq_topologicalKrullDim`: the dimension of a
  represented algebraic space is the Krull dimension of the representing scheme.
* `AlgebraicGeometry.Space.fiberDimension_le_iff`: a fibre-dimension bound by a natural number
  is a bound on the relative dimension at every point above the given one.

## Implementation notes

`AlgebraicGeometry.Space.fiberDimension` is an infimum over `WithBot ℕ∞`, so turning a bound on
it into a pointwise statement needs the infimum to be attained below a natural number; that is
what `AlgebraicGeometry.Space.fiberDimension_le_iff` supplies, using that `n` is not a
predecessor prelimit in `WithBot ℕ∞`.

The point topology of Tag 03BX, `AlgebraicGeometry.Space.pointTopology`, is defined for an
arbitrary presheaf, so none of the statements here carries an algebraicity hypothesis for the
sake of the topology alone.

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

/-- The dimension of a represented algebraic space is the Krull dimension of the representing
scheme: the identity is an étale chart, so the dimension at each point is the local dimension
of the scheme at the corresponding scheme point, and the Krull dimension of a topological space
is the supremum of its local dimensions. -/
theorem dimension_yoneda_eq_topologicalKrullDim (U : BigFppfOver B S hS) :
    dimension B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U) =
      topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) := by
  classical
  let X := (BigFppfOver.toScheme B S hS).obj U
  have hdim : topologicalKrullDim X = ⨆ x : X, topologicalKrullDimAt X x := by
    simpa only [TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim] using
      TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim X
  have hchart (p : FieldValuedPoint B S hS (yoneda.obj U)) :
      dimensionAtPoint B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)
        (p.class B S hS (yoneda.obj U)) = topologicalKrullDimAt X (schemePoint B S hS U p) :=
    dimensionAtPoint_eq_of_etale_chart B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)
      _ U (𝟙 (yoneda.obj U)) (presheaf_etale_id B S hS U) p rfl
  unfold dimension
  rw [hdim]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun x ↦ ?_)
  · obtain ⟨p, rfl⟩ := Quot.exists_rep x
    rw [hchart p]
    exact le_iSup (fun z : X ↦ topologicalKrullDimAt X z) (schemePoint B S hS U p)
  · rw [← schemePointRepresentative_point B S hS U x, ← hchart]
    exact le_iSup (fun y : points B S hS (yoneda.obj U) ↦
      dimensionAtPoint B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U) y) _

/-- A fibre-dimension bound by a natural number is exactly a bound on the relative dimension at
every point above the given point of the target: the infimum defining the fibre dimension is
attained at `n`, because `n` is not a predecessor prelimit in `WithBot ℕ∞`. -/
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
    change ((n : ℕ∞) : WithBot ℕ∞) ⋖ ((SuccOrder.succ (n : ℕ∞)) : WithBot ℕ∞)
    exact WithBot.coe_covBy_coe.mpr (Order.covBy_succ_of_not_isMax (by simp))

end AlgebraicGeometry.Space

end
