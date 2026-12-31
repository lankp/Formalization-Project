/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/StagesReindex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartNoetherianSituation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent

/-!
# The charts of a limit indexed by the stages

## Main definitions

* `AlgebraicGeometry.Space.LimitSituation.stagesSchemeDiagram`: the affine charts of the stages
  after the chosen one.
* `AlgebraicGeometry.Space.LimitSituation.stagesSchemeCone`: their limit.

## Main results

* `AlgebraicGeometry.Space.LimitSituation.isLimitStagesSchemeCone`: it is a limit.

## References

* [Stacks Project, Tag 07SI](https://stacks.math.columbia.edu/tag/07SI)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.LimitSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (A : LimitSituation B S hS X)

/-- The stages after the chosen index are the objects over it. -/
abbrev stagesOverEquivalence : A.Stagesᵒᵖ ≌ Over (op A.base) :=
  iciOpEquivalenceOverOp A.base

variable {U₀ : BigAffineFppf B S hS}
    {f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ A.system.obj (op A.base)}
    (C : AffineChartSystem B S hS (op A.base) A.system U₀ f₀)

/-- A chart system as a system of schemes indexed by the stages. -/
noncomputable abbrev stagesSchemeDiagram : A.Stagesᵒᵖ ⥤ Scheme.{u} :=
  (stagesOverEquivalence A).functor ⋙ C.schemeDiagram

/-- A chart is affine. -/
theorem isAffine_stagesSchemeDiagram_obj (a : A.Stagesᵒᵖ) :
    IsAffine ((stagesSchemeDiagram A C).obj a) :=
  C.isAffine_obj _

/-- The limit of a chart system as a cone indexed by the stages. -/
noncomputable def stagesSchemeCone (L : AffineChartSystem.LimitBridge C) :
    Cone (stagesSchemeDiagram A C) :=
  ((BigFppfOver.toScheme B S hS).mapCone L.cone).whisker (stagesOverEquivalence A).functor

/-- The cone indexed by the stages is a limit. -/
noncomputable def isLimitStagesSchemeCone (L : AffineChartSystem.LimitBridge C) :
    IsLimit (stagesSchemeCone A C L) :=
  L.schemeIsLimit.whiskerEquivalence (stagesOverEquivalence A)

end AlgebraicGeometry.Space.LimitSituation
