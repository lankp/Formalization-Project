/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartProjectionSpellingAgreement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeChartUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageIsoComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompIsoEtaleRestriction
public import Preliminaries.Categories.Adjunction.ConjugateCompTransfer

/-!
# The two chart projections of a direct image agree

Let `f : X ⟶ Y` be a representable morphism of algebraic spaces, `F` a sheaf of sets on the small
étale site of `X` and `V` an étale chart of `Y`. The sections of `f_*F` over `V` are a limit over
the étale charts of `X` above `X ×_Y V`, and `X ×_Y V` is itself such a chart.

## Main results

* `AlgebraicGeometry.Space.chartSetProj_eq_moduleChartProjection`: the projection
  `AlgebraicGeometry.Space.chartSetProj` to the chart `X ×_Y V` is
  `AlgebraicGeometry.Space.moduleChartProjection` at the index of this chart.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- For a representable `f : X ⟶ Y`, the projection `AlgebraicGeometry.Space.chartSetProj` of a
section of `f_*F` over `V` to the chart `V ×_Y X` is `AlgebraicGeometry.Space.moduleChartProjection`
at the index of this chart. -/
theorem chartSetProj_eq_moduleChartProjection (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (V : SmallEtale B S hS Y.1)
    (z : ((smallEtaleDirectImage B S hS f).obj F).obj.obj (op V)) :
    chartSetProj B S hS f hrep F V z =
      (moduleChartProjection B S hS f V (chartBaseChangeArrow B S hS f hrep V)).app F z :=
  (moduleChartProjection_app B S hS f V _ F z).symm

end AlgebraicGeometry.Space
