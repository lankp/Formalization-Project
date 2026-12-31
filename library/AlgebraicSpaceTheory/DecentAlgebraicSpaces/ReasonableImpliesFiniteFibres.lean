/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ReasonableImpliesFiniteFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.BoundedPointFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Conditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable

/-!
# Finite fibres of the charts of a reasonable algebraic space

Let `X` be a reasonable algebraic space and `U ⟶ X` an étale chart by an affine scheme. Then `U` and
`U ×_X U` have finite fibres over the points of `X`.

## Main results

* `AlgebraicGeometry.Space.hasFiniteChartAndRelationFibersAtEveryPoint_of_isReasonableSpace`: the
  finiteness of the fibres

## References

* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- For every étale chart `U ⟶ X` of a reasonable algebraic space by an affine scheme, `U` and
`U ×_X U` have finite fibres over the points of `X`. -/
@[stacks 03JX "(delta) implies (gamma)"]
theorem hasFiniteChartAndRelationFibersAtEveryPoint_of_isReasonableSpace
    (hr : IsReasonableSpace B S hS X) :
    HasFiniteChartAndRelationFibersAtEveryPoint B S hS X := by
  intro x U hU φ hφ
  have hbound := hr U hU φ hφ
  have hchart := finite_pointFiber_of_hasUniversallyBoundedFibers B S hS U φ hbound x
  refine ⟨hchart, ?_⟩
  obtain ⟨V, i, p, hpb, hV⟩ := hasUniversallyBoundedFibers_baseChange B S hS φ hφ.rep U φ hbound
  refine ((hchart.preimage' fun y _ ↦ finite_pointFiber_of_hasUniversallyBoundedFibers B S hS V p hV
    y).image
    (pointsMap B S hS _ hpb.flip.isoPullback.hom)).subset fun r hr ↦ ?_
  obtain ⟨v, rfl⟩ := pointsMap_surjective_of_isIso B S hS hpb.flip.isoPullback.hom r
  refine ⟨v, ?_, rfl⟩
  rwa [Set.mem_preimage, ← pointsMap_comp_apply, ← Category.assoc, hpb.flip.isoPullback_hom_fst,
    pointsMap_comp_apply] at hr

end AlgebraicGeometry.Space

end
