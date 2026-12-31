/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePullbackSectionGenerators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSectionChartValue

/-!
# Morphisms out of a pullback of modules, on sections

Let $g : X → X'$ be a morphism of algebraic spaces, $M$ an $𝒪_{X'}$-module and $N$ an $𝒪_X$-module.
A morphism $u : g^*M → N$ corresponds to a linear map $M → N$ of sections along $g$. The value of
this map on a section `s` is $u(g^*s)$.

## Main definitions

* `AlgebraicGeometry.Space.modulePullbackUnitSection`: the pullback $g^*s$ of a section of $M$ over
  a chart.
* `AlgebraicGeometry.Space.modulePullbackHomFMap`: the linear map of sections along $g$ that
  corresponds to a morphism $g^*M → N$.

## Main results

* `AlgebraicGeometry.Space.modulePullbackHomFMap_app`: its value at `s` is $u(g^*s)$.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X X' : AlgebraicSpaces B S hS} (g : X ⟶ X')
    (M : Modules.{u, u} B S hS X'.1 X'.2) (N : Modules.{u, u} B S hS X.1 X.2)

/-! ### The pullback of a section -/

/-- The pullback of a section `s` of $M$ over the chart `d.V` of $X'$ to the chart `d.U` of $X$: the
value at `s` of the unit $M → g_*g^*M$, projected to `d.U`. -/
def modulePullbackUnitSection (d : ChartDiagram B S hS X.1 X'.1 g.hom)
    (s : M.val.obj (op d.V)) : ((modulePullback B S hS g).obj M).val.obj (op d.U) :=
  modulePushforwardCounitApp B S hS g ((modulePullback B S hS g).obj M) d
    (((modulePullbackAdjunction B S hS g).unit.app M).val.app (op d.V) s)

/-- The definition of `AlgebraicGeometry.Space.modulePullbackUnitSection` as an equation. -/
private theorem modulePullbackUnitSection_eq (d : ChartDiagram B S hS X.1 X'.1 g.hom)
    (s : M.val.obj (op d.V)) :
    modulePullbackUnitSection B S hS g M d s =
      modulePushforwardCounitApp B S hS g ((modulePullback B S hS g).obj M) d
        (((modulePullbackAdjunction B S hS g).unit.app M).val.app (op d.V) s) :=
  rfl

/-! ### The linear map of sections of a morphism -/

/-- The linear map $M → N$ of sections along $g$ that corresponds to a morphism $u : g^*M → N$ of
$𝒪_X$-modules. -/
def modulePullbackHomFMap (u : (modulePullback B S hS g).obj M ⟶ N) :
    ModuleFMap B S hS g N M :=
  modulePushforwardHomEquiv B S hS g N M
    ((modulePullbackAdjunction B S hS g).homEquiv M N u)

/-- The definition of `AlgebraicGeometry.Space.modulePullbackHomFMap` on sections. -/
private theorem modulePullbackHomFMap_app_eq (u : (modulePullback B S hS g).obj M ⟶ N)
    (d : ChartDiagram B S hS X.1 X'.1 g.hom) (s : M.val.obj (op d.V)) :
    (modulePullbackHomFMap B S hS g M N u).app d s =
      modulePushforwardCounitApp B S hS g N d
        (((modulePullbackAdjunction B S hS g).homEquiv M N u).val.app (op d.V) s) :=
  rfl

/-- The morphism $M → g_*N$ adjoint to $u : g^*M → N$ is the unit followed by $g_*u$, on sections.
-/
private theorem homEquiv_val_app_apply (u : (modulePullback B S hS g).obj M ⟶ N)
    (W : (SmallEtale B S hS X'.1)ᵒᵖ) (s : M.val.obj W) :
    ((modulePullbackAdjunction B S hS g).homEquiv M N u).val.app W s =
      ((modulePushforward B S hS g).map u).val.app W
        (((modulePullbackAdjunction B S hS g).unit.app M).val.app W s) :=
  have hψ : (modulePullbackAdjunction B S hS g).homEquiv M N u =
      (modulePullbackAdjunction B S hS g).unit.app M ≫
        (modulePushforward B S hS g).map u :=
    Adjunction.homEquiv_unit (modulePullbackAdjunction B S hS g) M N u
  (congrArg (fun a : M ⟶ (modulePushforward B S hS g).obj N ↦ a.val.app W s) hψ).trans
    (SheafOfModules.comp_val_app_apply ((modulePullbackAdjunction B S hS g).unit.app M)
      ((modulePushforward B S hS g).map u) W s)

/-- The linear map of sections that corresponds to $u : g^*M → N$ sends a section `s` of $M$ to the
value of `u` at the pullback of `s`. -/
theorem modulePullbackHomFMap_app (u : (modulePullback B S hS g).obj M ⟶ N)
    (d : ChartDiagram B S hS X.1 X'.1 g.hom) (s : M.val.obj (op d.V)) :
    (modulePullbackHomFMap B S hS g M N u).app d s =
      u.val.app (op d.U) (modulePullbackUnitSection B S hS g M d s) := by
  rw [modulePullbackUnitSection_eq B S hS g M d s]
  refine (modulePullbackHomFMap_app_eq B S hS g M N u d s).trans
    (Eq.trans ?_ (modulePushforwardCounitApp_map B S hS g u d
      (((modulePullbackAdjunction B S hS g).unit.app M).val.app (op d.V) s)))
  exact congrArg (modulePushforwardCounitApp B S hS g N d)
    (homEquiv_val_app_apply B S hS g M N u (op d.V) s)

end AlgebraicGeometry.Space

end
