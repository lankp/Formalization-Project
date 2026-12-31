/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartAtPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SheafCoproduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineBaseChangeLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange

/-!
# An affine étale chart through a point of an algebraic space

## Main results

* `AlgebraicGeometry.Space.exists_affine_etale_chart_at_point`: every point of an algebraic space is
  in the image of an étale morphism from an affine scheme.

## References

* [Stacks Project, Tag 03FX](https://stacks.math.columbia.edu/tag/03FX)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Every point of an algebraic space is in the image of an étale morphism from an affine scheme. -/
theorem exists_affine_etale_chart_at_point (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (x : points B S hS F) :
    ∃ (W : BigFppfOver B S hS) (b : yoneda.obj W ⟶ F),
      IsAffine ((BigFppfOver.toScheme B S hS).obj W) ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf b ∧
      ∃ w : points B S hS (yoneda.obj W),
        pointsMap B S hS (yoneda.obj W) b w = x := by
  obtain ⟨U, f, I, W, j, e, hfSurj, -, hWaffine, hιe, -, hjEtale, -⟩ :=
    IsAlgebraicSpace.exists_affine_coproduct_atlas B S hS F hF
  -- The chart is surjective on points, so the prescribed point comes from one of the chart.
  obtain ⟨y, hy⟩ := isSurjective_of_presheafSurjective B S hS f hfSurj x
  -- The corresponding point of the chart's underlying scheme lies in a single summand.
  obtain ⟨i, w, hjw⟩ :=
    (isOpenImmersion_cover_disjoint_of_iso_sigma e hιe).2.1 (pointsToScheme B S hS U y)
  -- The point of the summand named by `w` maps to the prescribed point of the space.
  obtain ⟨v, hv⟩ := surjective_pointsToScheme B S hS (W i) w
  refine ⟨W i, yoneda.map (j i) ≫ f, hWaffine i, hjEtale i, v, ?_⟩
  have hjv : pointsMap B S hS (yoneda.obj (W i)) (yoneda.map (j i)) v = y :=
    injective_pointsToScheme B S hS U
      (by rw [pointsToScheme_pointsMap_yoneda, hv, hjw])
  rw [pointsMap_comp_apply, hjv, hy]

end AlgebraicGeometry.Space

end
