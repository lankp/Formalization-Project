/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/GlobalFunctionsColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: split in two; reduced to the declarations that this library needs; names of
modules.
-/
module

public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAtlas
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Yoneda

/-!
# Global functions along a morphism of charts
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Pullback of global regular functions is precomposition of charts.** The value of
`AlgebraicGeometry.Space.globalFunctionsMap f s` at a scheme chart `j` of the source is the
value of `s` at the chart `j ≫ f` of the target.

This is the compatibility of chart restriction with pullback, and it is stated over *all scheme
charts* rather than over the étale charts because that is where it is true: an étale chart `W`
of `V` composed with a morphism `f : V ⟶ U` of algebraic spaces is an étale chart of `U` only
when `f` is itself étale, whereas it is always a scheme chart. This is exactly why
`AlgebraicGeometry.Space.globalFunctionsMap` is defined through
`AlgebraicGeometry.Space.chartFunctions` and the bijection
`AlgebraicGeometry.Space.globalFunctionsChartEquiv`, and the step back to the étale charts is
that bijection's own defining property. -/
theorem globalFunctionsChartEquiv_globalFunctionsMap_val
    {U V : AlgebraicSpaces B S hS} (f : V ⟶ U) (s : globalFunctions' B S hS U.obj)
    (j : (CostructuredArrow yoneda V.obj)ᵒᵖ) :
    ((globalFunctionsChartEquiv B S hS V).val (globalFunctionsMap B S hS f s)).val j
      = ((globalFunctionsChartEquiv B S hS U).val s).val
          ((CostructuredArrow.map f.hom).op.obj j) :=
  congrArg (fun t ↦ t.val j) (globalFunctionsMap_chart B S hS f s)

/-- **The value of a global regular function at an étale chart is the value of its all-charts
extension there.** This is the defining property of
`AlgebraicGeometry.Space.globalFunctionsChartEquiv`, read elementwise. -/
theorem globalFunctionsChartEquiv_val_inclusion
    (U : AlgebraicSpaces B S hS) (s : globalFunctions' B S hS U.obj)
    (W : (SmallEtale B S hS U.obj)ᵒᵖ) :
    ((globalFunctionsChartEquiv B S hS U).val s).val
        ((SmallEtale.inclusion B S hS U.obj).op.obj W) = s.val W :=
  congrFun (congrArg Subtype.val ((globalFunctionsChartEquiv B S hS U).property s)) W

/-- **Chart restriction against pullback of global functions, at an étale chart.** The value at
an étale chart `W` of `V` of the pullback of `s` along `f : V ⟶ U` is the value of the
all-charts extension of `s` at the scheme chart of `U` obtained by composing `W` with `f`.

This is the form the separation clause of Stacks 07SI for the structure sheaf consumes: taking
`W` to be a chart of a stage coming from the chart system, the right-hand side is a restriction
of `s`'s value at the chart of the earlier stage, because the chart system's squares make the
two composites agree. -/
theorem globalFunctionsMap_val
    {U V : AlgebraicSpaces B S hS} (f : V ⟶ U) (s : globalFunctions' B S hS U.obj)
    (W : (SmallEtale B S hS V.obj)ᵒᵖ) :
    (globalFunctionsMap B S hS f s).val W
      = ((globalFunctionsChartEquiv B S hS U).val s).val
          ((CostructuredArrow.map f.hom).op.obj
            ((SmallEtale.inclusion B S hS V.obj).op.obj W)) := by
  rw [← globalFunctionsChartEquiv_val_inclusion B S hS V (globalFunctionsMap B S hS f s) W,
    globalFunctionsChartEquiv_globalFunctionsMap_val]

/-- **The chart-square identification.** Let `f : V ⟶ U` be a morphism of algebraic spaces,
`W` an étale chart of `V` and `W'` an étale chart of `U`, and suppose the scheme chart
`W ⟶ V ⟶ U` factors through `W'` by a morphism `γ` of charts of `U`. Then the value at `W` of
the pullback of `s` along `f` is the restriction along `γ` of the value of `s` at `W'`.

This is the form in which the separation clause of Stacks 07SI for the structure sheaf uses
`AlgebraicGeometry.Space.globalFunctionsMap_val`: taking `f` to be a transition morphism
`Xⱼ ⟶ Xᵢ` of the situation and `W`, `W'` the charts `Uⱼ`, `Uᵢ` of the chart system, the
Cartesian square of the system supplies `γ`, and the conclusion says that chart restriction
intertwines `AlgebraicGeometry.Space.globalFunctionsMap` with the transition map of the chart
system — which is exactly what lets the affine case of Stacks 01Z0 be applied to the chart
system and the conclusion carried back.

The hypothesis is a morphism of charts rather than an equation of charts because that is what
the Cartesian square gives and what the compatibility of the all-charts family consumes: the
family `AlgebraicGeometry.Space.globalFunctionsChartEquiv` produces is a section of the
presheaf of charts, so it converts any morphism of charts into a restriction identity. -/
theorem globalFunctionsMap_val_of_chartHom
    {U V : AlgebraicSpaces B S hS} (f : V ⟶ U) (s : globalFunctions' B S hS U.obj)
    (W : SmallEtale B S hS V.obj) (W' : SmallEtale B S hS U.obj)
    (γ : (CostructuredArrow.map f.hom).obj ((SmallEtale.inclusion B S hS V.obj).obj W) ⟶
      (SmallEtale.inclusion B S hS U.obj).obj W') :
    (globalFunctionsMap B S hS f s).val (op W)
      = ((BigFppfOver.toScheme B S hS).map γ.left).appTop.hom (s.val (op W')) := by
  rw [globalFunctionsMap_val, ← globalFunctionsChartEquiv_val_inclusion B S hS U s (op W')]
  exact (((globalFunctionsChartEquiv B S hS U).val s).property γ.op).symm

end AlgebraicGeometry.Space

end
