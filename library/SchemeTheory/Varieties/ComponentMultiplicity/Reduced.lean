/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ComponentMultiplicity/Reduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.Varieties.ComponentDegrees.Basic
public import SchemeTheory.Varieties.ComponentDegrees.Rank
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Curve.Degree
public import Preliminaries.Tags.StacksAttribute

/-!
# Components of a reduced scheme have multiplicity one

The multiplicity of a one-dimensional irreducible component of a scheme, in the sense of Stacks
Tag 0AYW, is the length of the local ring at its generic point. On a reduced scheme that local
ring is a field, so every component has multiplicity one and the component formula of Tag 0AYW
loses its weights. This is the base case `e = 0` of the induction in the source proof of that
tag, where `X` equals its own reduction.

This file connects the two halves that were proved separately and could not meet:
`AlgebraicGeometry.length_stalk_eq_one_of_isMax` is stated for a point maximal in the
specialization order, and `DCAG.AlgebraicGeometry.ComponentDegrees.isMax_of_mem_genericPoints`
says a generic point is such a point. It also records what the component formula says when `X`
is in addition irreducible: the index set is a singleton and the whole sum is the degree on the
single component.

## Main results

* `DCAG.AlgebraicGeometry.ComponentDegrees.genericPointsOne_eq_singleton`: an irreducible
  scheme of dimension one has exactly one one-dimensional component, indexed by its generic
  point.

## Implementation notes

`componentMultiplicity` is valued in `ℕ`, obtained from the length in `ℕ∞` by `ENat.toNat`, so
the multiplicity-one statement needs no finiteness hypothesis: `(1 : ℕ∞).toNat = 1` outright.
In particular neither properness nor a dimension bound appears in
`componentMultiplicity_eq_one_of_isReduced`, where
`DCAG.AlgebraicGeometry.ComponentDegrees.componentMultiplicity_cast` would have required both.

`isIso_reducedComponentι_of_isIntegral` is proved by applying
`DCAG.AlgebraicGeometry.ComponentDegrees.exists_isIso_hom_to_reducedComponent` to the identity
of `X`, which is a closed immersion with integral source whose generic point is the index. The
morphism it produces is a two-sided inverse of the component's closed immersion, by
`CategoryTheory.IsIso.inv_eq_of_hom_inv_id`.

**What is not proved here, and where the base case is finished.** Tag 0AYW for an integral `X` of
dimension one is not proved in this file and nothing here carries the attribute. By
`finsum_componentDegree_of_isIntegral` its two sides are `curveDegree k f hX E rank` and
`curveDegree` of the pullback of `ℰ` along `reducedComponentι X ξ` over
`reducedComponentι X ξ ≫ f`; by `isIso_reducedComponentι_of_isIntegral` that morphism is an
isomorphism. So the base case is exactly the statement that `AlgebraicGeometry.curveDegree` is
invariant under an isomorphism of schemes over the base — the companion, across an isomorphism of
*schemes*, of `AlgebraicGeometry.curveDegree_eq_of_iso`, which is invariance across an isomorphism
of *modules* on one scheme. That companion is `AlgebraicGeometry.curveDegree_pullback` of
`StacksFrontier.AlgebraicGeometry.EulerCharIso.SchemeIsoDegree`, and
`DCAG.AlgebraicGeometry.ComponentDegrees.curveDegree_eq_finsum_componentDegree_of_isIntegral` of
`StacksFrontier.AlgebraicGeometry.ComponentMultiplicity.Integral` is the base case assembled from it
and the two halves above.

## References

* [Stacks Project, Tag 0AYW](https://stacks.math.columbia.edu/tag/0AYW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace DCAG.AlgebraicGeometry.ComponentDegrees

universe u

/-- An irreducible scheme of dimension one has exactly one one-dimensional irreducible
component, indexed by its generic point. -/
theorem genericPointsOne_eq_singleton (X : Scheme.{u}) [IrreducibleSpace X]
    (hX : topologicalKrullDim (X : Type u) = 1) :
    genericPointsOne X = {genericPoint (X : Type u)} := by
  have hgp : genericPoints (X : Type u) = {genericPoint (X : Type u)} := genericPoints_eq_singleton
  have hcl : closure ({genericPoint (X : Type u)} : Set X) = Set.univ := by
    simp [genericPoint_closure (α := (X : Type u))]
  have hdimcl : topologicalKrullDim (closure ({genericPoint (X : Type u)} : Set X)) = 1 := by
    rw [hcl]
    exact (IsHomeomorph.topologicalKrullDim_eq _
      (Homeomorph.Set.univ (X : Type u)).isHomeomorph).trans hX
  ext x
  rw [mem_genericPointsOne_iff, hgp, Set.mem_singleton_iff]
  refine ⟨fun h => h.1, ?_⟩
  rintro rfl
  exact ⟨rfl, hdimcl⟩

/-- The generic point of an irreducible scheme of dimension one indexes a one-dimensional
component. -/
theorem genericPoint_self_mem_genericPointsOne (X : Scheme.{u}) [IrreducibleSpace X]
    (hX : topologicalKrullDim (X : Type u) = 1) :
    genericPoint (X : Type u) ∈ genericPointsOne X := by
  rw [genericPointsOne_eq_singleton X hX]
  rfl

end DCAG.AlgebraicGeometry.ComponentDegrees

end
