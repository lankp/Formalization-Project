/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Flat/StrictHenselizationConditionsTwo.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartNeighborhood
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.StrictHenselization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointOfFieldValuedPoint
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationComponentLift

/-!
# The closed point of the strict henselization

Let `ȳ` be a geometric point of an algebraic space `Y` above a point `y`.  The closed point of the
strict henselization `Y^{sh}` of `Y` at `ȳ` maps to `y`.

## Main results

* `AlgebraicGeometry.Space.pointsMap_strictHenselizationToSpace_closedPoint`: the statement above.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0CVB
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] pointTopology

/-! ### The closed point -/

section ClosedPoint

variable {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
  (ybar : GeometricPoint B S hS Y)

/-- The point of the scheme `Y^{sh}` that underlies its closed point is the closed point of the
spectrum of the étale local ring. -/
theorem pointsToScheme_strictHenselizationClosedPoint :
    pointsToScheme B S hS (strictHenselizationObj hY ybar)
        (strictHenselizationClosedPoint hY ybar) =
      (show strictHenselizationScheme hY ybar from IsLocalRing.closedPoint _) :=
  pointsToScheme_presheafPoint B S hS _ _ _

/-- The closed point of `Y^{sh}` maps to the point of the chosen étale chart given by the lift of
`ȳ`. -/
theorem pointsMap_strictHenselizationToChart_closedPoint :
    pointsMap B S hS (yoneda.obj (strictHenselizationObj hY ybar))
        (yoneda.map (strictHenselizationToChart hY ybar))
        (strictHenselizationClosedPoint hY ybar) =
      (chartFieldValuedPoint (strictHenselizationNbhd hY ybar)).class B S hS
        (yoneda.obj (strictHenselizationNbhd hY ybar).chart.obj.left) := by
  refine injective_pointsToScheme B S hS _ ?_
  have key : strictHenselizationSchemeToChart hY ybar
      (IsLocalRing.closedPoint (AlgebraicGeometry.etaleLocalRing (strictHenselizationSite hY ybar)
        (strictHenselizationChart hY ybar) (contains_strictHenselizationSite hY ybar)
        (strictHenselizationChartPoint hY ybar))) =
      (strictHenselizationChartPoint hY ybar).hom default := by
    rw [← geometricPointToStrictHenselization_base_default, ← Scheme.Hom.comp_apply,
      geometricPointToStrictHenselization_comp]
  rw [pointsToScheme_pointsMap_yoneda, pointsToScheme_strictHenselizationClosedPoint]
  exact key.trans (pointsToScheme_class_eq B S hS (strictHenselizationNbhd hY ybar).chart.obj.left
    (chartFieldValuedPoint (strictHenselizationNbhd hY ybar))
    (default : (strictHenselizationChartPoint hY ybar).source)).symm

/-- If `ȳ` lies above `y`, the closed point of `Y^{sh}` maps to `y`. -/
theorem pointsMap_strictHenselizationToSpace_closedPoint {y : points B S hS Y}
    (hybar : ybar.LiesOver y) :
    pointsMap B S hS (yoneda.obj (strictHenselizationObj hY ybar))
        (strictHenselizationToSpace hY ybar) (strictHenselizationClosedPoint hY ybar) = y := by
  rw [strictHenselizationToSpace, pointsMap_comp_apply,
    pointsMap_strictHenselizationToChart_closedPoint, chartFieldValuedPoint_pointsMap]
  exact hybar

end ClosedPoint

end AlgebraicGeometry.Space

end
