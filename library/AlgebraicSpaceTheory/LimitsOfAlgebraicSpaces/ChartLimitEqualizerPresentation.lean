/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ChartLimitEqualizerPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartLimitEtaleChart

/-!
# The limit of a chart system as an étale chart

Let `X` be the limit in a limit situation and `U = lim Uᵢ` the limit of a chart system of the chosen
stage. Then `U` is an étale chart of `X`; it is surjective if the chart of the stage is.

## Main definitions

* `AlgebraicGeometry.Space.LimitSituation.limitEtaleChart`: the limit of a chart system, as an
  object of the small étale site of the limit algebraic space.

## References

* [Stacks Project, Tag 07SI](https://stacks.math.columbia.edu/tag/07SI)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space.LimitSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  (A : LimitSituation B S hS X)

/-! ### The limit of a chart system in the small étale site of the limit -/

section Chart

variable {U₀ : BigAffineFppf B S hS}
  {f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ A.system.obj (op A.base)}
  (C : AffineChartSystem B S hS (op A.base) A.system U₀ f₀)
  (L : AffineChartSystem.LimitBridge C)
  (hf₀ : IsEtaleChart B S hS (A.system.obj (op A.base)) (CostructuredArrow.mk f₀))

/-- The limit of a chart system, as an object of the small étale site of the limit algebraic space.
-/
noncomputable def limitEtaleChart : SmallEtale B S hS X :=
  ⟨CostructuredArrow.mk (A.limitChartToSpace C L), A.isEtaleChart_limitChartToSpace C L hf₀⟩

/-- The limit chart is surjective on points if the chart of the chosen stage is. -/
theorem isSurjective_limitEtaleChart (hsurj : IsSurjective B S hS f₀) :
    IsSurjective B S hS (A.limitEtaleChart C L hf₀).1.hom :=
  A.isSurjective_limitChartToSpace C L hsurj

end Chart

end AlgebraicGeometry.Space.LimitSituation

end
