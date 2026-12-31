/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FactorThroughOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence

/-!
# Factoring a morphism through an open subspace

## Main results

* `AlgebraicGeometry.Space.factorsThrough_openSubspace_iff_points`: a morphism of algebraic spaces
  over `S` factors through an open subspace of its target exactly when its image on points lies in
  the points of the subspace.

## References

* [Stacks Project, Tag 03IE](https://stacks.math.columbia.edu/tag/03IE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A morphism of algebraic spaces over `S` factors through an open subspace of its target exactly
when its image on points lies in the points of the subspace. -/
@[stacks 03IE]
theorem factorsThrough_openSubspace_iff_points
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (_hX : IsAlgebraicSpace B S hS X)
    (_hY : IsAlgebraicSpace B S hS Y)
    (U : Subfunctor X) (hU : IsOpenSubspace B S hS U)
    (f : Y ⟶ X) :
    (∃ g : Y ⟶ U.toFunctor, g ≫ U.ι = f) ↔
      (Set.range (pointsMap B S hS Y f) ⊆
        Set.range (pointsMap B S hS U.toFunctor U.ι)) := by
  refine ⟨?_, exists_comp_ι_eq_of_range_pointsMap_subset B S hS f hU⟩
  rintro ⟨g, rfl⟩ z ⟨y, rfl⟩
  exact ⟨pointsMap B S hS Y g y, (pointsMap_comp_apply B S hS g U.ι y).symm⟩

end AlgebraicGeometry.Space

end
