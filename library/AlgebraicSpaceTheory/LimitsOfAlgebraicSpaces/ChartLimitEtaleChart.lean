/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ChartLimitEtaleChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartSystemEtalePresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOfPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDirectImageChartEqualizer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite

/-!
# The limit of the chart system is a surjective étale chart of the limit

Let `X` be the limit in a limit situation, `X₀` its chosen stage and `U₀ ⟶ X₀` a morphism from an
affine scheme. The limit `U = lim Uᵢ` of the charts `Uᵢ = Xᵢ ×_{X₀} U₀` is the fibre product
`X ×_{X₀} U₀`. If `U₀ ⟶ X₀` is étale, then so is `U ⟶ X`, and `U ⟶ X` is surjective if `U₀ ⟶ X₀` is.

## Main definitions

* `AlgebraicGeometry.Space.LimitSituation.limitIso`: the isomorphism from the categorical limit of
  the system of a limit situation to its limit `X`.
* `AlgebraicGeometry.Space.LimitSituation.limitChartToSpace`: the morphism from the limit of a chart
  system to the limit algebraic space.

## Main results

* `AlgebraicGeometry.Space.LimitSituation.isPullback_limitChartToSpace`: the limit of a chart system
  is the fibre product `X ×_{X₀} U₀` of the limit algebraic space with the scheme `U₀` over the
  chosen stage.
* `AlgebraicGeometry.Space.LimitSituation.isEtaleChart_limitChartToSpace`: the limit of a chart
  system is an étale chart of the limit algebraic space if `U₀` is an étale chart of the chosen
  stage.
* `AlgebraicGeometry.Space.LimitSituation.isSurjective_limitChartToSpace`: the limit of a chart
  system is surjective on points of the limit algebraic space if `U₀ ⟶ X₀` is surjective on points.

## References

* [Stacks Project, Tag 07SI](https://stacks.math.columbia.edu/tag/07SI)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03MH](https://stacks.math.columbia.edu/tag/03MH)
* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

namespace LimitSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  (A : LimitSituation B S hS X)

/-- The isomorphism from the categorical limit of the system of a limit situation to its limit `X`.
-/
noncomputable def limitIso : limit A.system ≅ X :=
  (limit.isLimit A.system).conePointUniqueUpToIso A.isLimitCone

/-- `limitIso` is compatible with the projections to the stages. -/
theorem limitIso_hom_comp_π (i : A.Iᵒᵖ) :
    A.limitIso.hom ≫ A.π.app i = limit.π A.system i :=
  (limit.isLimit A.system).conePointUniqueUpToIso_hom_comp A.isLimitCone i

section Chart

variable {U₀ : BigAffineFppf B S hS}
  {f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ A.system.obj (op A.base)}
  (C : AffineChartSystem B S hS (op A.base) A.system U₀ f₀)
  (L : AffineChartSystem.LimitBridge C)

/-- The morphism from the limit of a chart system to the limit algebraic space. -/
noncomputable def limitChartToSpace : yoneda.obj L.cone.pt ⟶ X :=
  L.toLimit ≫ A.limitIso.hom

/-- The limit of a chart system is the fibre product `X ×_{X₀} U₀` of the limit algebraic space with
the scheme `U₀` over the chosen stage. -/
theorem isPullback_limitChartToSpace :
    IsPullback (A.limitChartToSpace C L) L.toBase (A.π.app (op A.base)) f₀ :=
  L.isPullback.of_iso' (Iso.refl _) A.limitIso.symm (Iso.refl _) (Iso.refl _)
    (by simp [limitChartToSpace]) (by simp)
    (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.inv_comp_eq,
      A.limitIso_hom_comp_π]) (by simp)

/-- The limit of a chart system is an étale chart of the limit algebraic space if `U₀` is an étale
chart of the chosen stage. -/
theorem isEtaleChart_limitChartToSpace
    (hf₀ : IsEtaleChart B S hS (A.system.obj (op A.base)) (CostructuredArrow.mk f₀)) :
    IsEtaleChart B S hS X (CostructuredArrow.mk (A.limitChartToSpace C L)) :=
  (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
    (A.isPullback_limitChartToSpace C L).flip hf₀

/-- The limit of a chart system is surjective on points of the limit algebraic space if `U₀ ⟶ X₀` is
surjective on points. -/
theorem isSurjective_limitChartToSpace (hsurj : IsSurjective B S hS f₀) :
    IsSurjective B S hS (A.limitChartToSpace C L) := by
  intro z
  obtain ⟨x, hx⟩ := hsurj (pointsMap B S hS X (A.π.app (op A.base)) z)
  obtain ⟨w, hw, -⟩ :=
    exists_points_of_isPullback B S hS (A.isPullback_limitChartToSpace C L) z x hx.symm
  exact ⟨w, hw⟩

end Chart

end LimitSituation

end AlgebraicGeometry.Space

end
