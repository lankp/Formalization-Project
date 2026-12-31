/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartModuleGlueing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSheaves
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp

/-!
# The restriction of modules to étale charts

## Main definitions

* `AlgebraicGeometry.Space.chartModuleInverseImage`: the pullback of modules along a morphism of
  étale charts of `X`.
* `AlgebraicGeometry.Space.chartModuleRestriction`: the restriction of an `𝒪_X`-module to an étale
  chart.
* `AlgebraicGeometry.Space.chartModuleRestrictionComp`: the restriction to a chart is compatible
  with morphisms of charts.

## References

* [Stacks Project, Tag 03LY](https://stacks.math.columbia.edu/tag/03LY)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### The chartwise pullbacks of modules -/

/-- The pullback of modules along a morphism of étale charts of `X`. -/
@[stacks 03LY "the chartwise pullback of modules"]
noncomputable def chartModuleInverseImage {V U : SmallEtale B S hS X.1} (f : V ⟶ U) :
    Modules.{u, u} B S hS (chartSpace B S hS X U).1 (chartSpace B S hS X U).2 ⥤
      Modules.{u, u} B S hS (chartSpace B S hS X V).1 (chartSpace B S hS X V).2 :=
  modulePullback B S hS (chartMap B S hS X f)

/-- The restriction of an `𝒪_X`-module to an étale chart. -/
noncomputable def chartModuleRestriction (U : SmallEtale B S hS X.1) :
    Modules.{u, u} B S hS X.1 X.2 ⥤
      Modules.{u, u} B S hS (chartSpace B S hS X U).1 (chartSpace B S hS X U).2 :=
  modulePullback B S hS (chartToSpace B S hS X U)

/-- The restriction to a chart is compatible with morphisms of charts. -/
@[stacks 03LY "compatibility of chart restriction with the chartwise pullback"]
noncomputable def chartModuleRestrictionComp {V U : SmallEtale B S hS X.1} (f : V ⟶ U) :
    chartModuleRestriction B S hS X U ⋙ chartModuleInverseImage B S hS X f ≅
      chartModuleRestriction B S hS X V :=
  modulePullbackCompIso B S hS (chartMap B S hS X f) (chartToSpace B S hS X U) ≪≫
    eqToIso (congrArg (fun k ↦ modulePullback B S hS k)
      (chartMap_comp_chartToSpace B S hS X f))

end AlgebraicGeometry.Space

end
