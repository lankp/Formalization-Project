/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/SeparatedRelationSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitSituation

/-!
# Chart systems of a limit situation

## Main definitions

* `AlgebraicGeometry.Space.LimitSituation.chartSystem`: the chart system of a morphism from an
  affine scheme to the chosen stage.
* `AlgebraicGeometry.Space.LimitSituation.chartLimitBridge`: its limit.

## References

* [Stacks Project, Tag 07SI](https://stacks.math.columbia.edu/tag/07SI)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
* [Stacks Project, Tag 03WF](https://stacks.math.columbia.edu/tag/03WF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace LimitSituation

variable {B S hS} {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (A : LimitSituation B S hS X)

variable (V : BigAffineFppf B S hS)
    (g : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj V) ⟶ A.system.obj (op A.base))

/-- The chart system of a morphism from an affine scheme to the chosen stage. -/
noncomputable def chartSystem :
    AffineChartSystem B S hS (op A.base) A.system V g :=
  affineChartSystem B S hS (op A.base) A.system V g fun f ↦ A.transition_affine f

/-- The limit of the chart system, if the index set has fewer elements than the cofinality of the
cutoff. -/
noncomputable def chartLimitBridge (hI : #A.I < B.cutoff.ord.cof) :
    AffineChartSystem.LimitBridge (A.chartSystem V g) :=
  (A.chartSystem V g).limitBridgeOfIsSiteSmall (.of_lt_cof_op hI)

end LimitSituation

end AlgebraicGeometry.Space
