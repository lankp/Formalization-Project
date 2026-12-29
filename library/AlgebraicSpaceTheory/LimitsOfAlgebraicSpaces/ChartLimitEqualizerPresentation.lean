/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ChartLimitEqualizerPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartLimitEtaleChart

/-!
# The equalizer presentation of Stacks 07SI at the limit

Let `X` be the limit of a limit situation and let `U = lim Uᵢ` be the limit of a chart system of
the chosen stage, with relation system `R = lim Rᵢ`. Then `U` is an étale chart of `X`, `R` is
`U ×_X U`, and the global sections of the structure sheaf of `X` are the global functions on `U`
equalized by the two maps `R ⟶ U` (Stacks 03M8).

## Main definitions

* `AlgebraicGeometry.Space.LimitSituation.limitEtaleChart`: the limit of a chart system, as an
  object of the small étale site of the limit algebraic space.

## References

* [Stacks Project, Tag 07SI](https://stacks.math.columbia.edu/tag/07SI)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
* [Stacks Project, Tag 07SG](https://stacks.math.columbia.edu/tag/07SG)
* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space.LimitSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})} {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  (A : LimitSituation B S hS hZ X)

/-! ### The limit of a chart system in the small étale site of the limit -/

section Chart

variable {U₀ : BigAffineFppf B S hS}
  {f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ A.system.obj (op A.base)}
  (C : AffineChartSystem B S hS (op A.base) A.system U₀ f₀)
  (L : AffineChartSystem.LimitBridge C)
  (hf₀ : IsEtaleChart B S hS (A.system.obj (op A.base)) (CostructuredArrow.mk f₀))

/-- The limit of a chart system, as an object of the small étale site of the limit algebraic
space. -/
noncomputable def limitEtaleChart : SmallEtale B S hS X :=
  ⟨CostructuredArrow.mk (A.limitChartToSpace C L), A.isEtaleChart_limitChartToSpace C L hf₀⟩

/-- The limit chart is surjective on points as soon as the chart of the chosen stage is. -/
theorem isSurjective_limitEtaleChart (hsurj : IsSurjective B S hS f₀) :
    IsSurjective B S hS (A.limitEtaleChart C L hf₀).1.hom :=
  A.isSurjective_limitChartToSpace C L hsurj

end Chart

end AlgebraicGeometry.Space.LimitSituation

end
