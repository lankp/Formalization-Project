/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DimensionEtaleInvariance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange

/-!
# The dimension under an étale morphism

## Main results

* `AlgebraicGeometry.Space.dimensionAtPoint_eq_of_isEtale`: an étale morphism preserves the
  dimension at a point.
* `AlgebraicGeometry.Space.localRingDimension_pointsMap_of_etale`: an étale morphism preserves the
  dimension of the local ring at a point.
* `AlgebraicGeometry.Space.dimension_eq_of_isEtale_of_isSurjective`: a surjective étale morphism
  preserves the dimension.

## References

* [Stacks Project, Tag 0A4H](https://stacks.math.columbia.edu/tag/0A4H)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- An étale morphism preserves the dimension at a point. -/
@[stacks 0A4H "dimension_at_point"]
theorem dimensionAtPoint_eq_of_isEtale (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsEtale B S hS f)
    (x : points B S hS X) :
    dimensionAtPoint B S hS X hX x =
      dimensionAtPoint B S hS Y hY (pointsMap B S hS X f x) := by
  obtain ⟨U, a, ha, p, hp⟩ := exists_etale_chart_at_point B S hS X hX x
  have hpf : pointsMap B S hS (yoneda.obj U) (a ≫ f) (p.class B S hS (yoneda.obj U)) =
      pointsMap B S hS X f x := by rw [pointsMap_comp_apply, hp]
  rw [dimensionAtPoint_eq_of_etale_chart B S hS X hX x U a ha p hp,
    dimensionAtPoint_eq_of_etale_chart B S hS Y hY _ U (a ≫ f) (hf U a ha) p hpf]

/-- An étale morphism preserves the dimension of the local ring at a point. -/
@[stacks 0A4H "dimension_local_ring"]
theorem localRingDimension_pointsMap_of_etale (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsEtale B S hS f)
    (x : points B S hS X) :
    localRingDimension B S hS (pointsMap B S hS X f x) = localRingDimension B S hS x := by
  obtain ⟨U, a, u, ha, ⟨p, rfl, hp⟩, hdim⟩ :=
    (localRingDimension_eq_iff_hasChartLocalRingDimension B S hS hX x _).mp rfl
  refine (localRingDimension_eq_iff_hasChartLocalRingDimension B S hS hY _ _).mpr
    ⟨U, a ≫ f, _, hf U a ha, ⟨p, rfl, ?_⟩, hdim⟩
  rw [pointsMap_comp_apply, hp]

/-- A surjective étale morphism preserves the dimension. -/
@[stacks 0A4H "dimension_surjective"]
theorem dimension_eq_of_isEtale_of_isSurjective (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsEtale B S hS f)
    (hfs : IsSurjective B S hS f) :
    dimension B S hS X hX = dimension B S hS Y hY :=
  hfs.iSup_congr _ fun x ↦ (dimensionAtPoint_eq_of_isEtale B S hS hX hY f hf x).symm

end AlgebraicGeometry.Space

end
