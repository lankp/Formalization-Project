/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleBaseChangeChartSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeMapUnitSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSectionGenerators
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators

/-!
# The base change map of a square of algebraic spaces, on the sections over an étale chart

Let `i ≫ f = f' ≫ g` be a commutative square of algebraic spaces with `f : X ⟶ Y` and `g : Y' ⟶ Y`,
let `K` be an `𝒪_X`-module and `d` a pair of étale charts of `Y'` and `Y` over `g`. The base change
map `g^*f_*K ⟶ f'_*i^*K` is computed on the sections over the chart of `Y'`.

## Main results

* `AlgebraicGeometry.Space.val_app_modulePullbackUnitSection_moduleBaseChangeMap`: for any
  commutative square, the base change map sends the unit section of `s` at `d` to the chart
  component at `d` of the direct image along `f` of the unit along `i`, followed by the comparison
  of the two composite direct images around the square, evaluated at `s`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X X' Y Y' : AlgebraicSpaces B S hS} (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y)
    (g : Y' ⟶ Y)

/-- The base change map `g^*f_*K ⟶ f'_*i^*K` sends the section of `g^*f_*K` over `d.U` given by a
section `s` of `f_*K` over `d.V` to the one given by the image of `s` under
`f_*K ⟶ f_*i_*i^*K ≅ g_*f'_*i^*K`. -/
theorem val_app_modulePullbackUnitSection_moduleBaseChangeMap (comm : i ≫ f = f' ≫ g)
    (K : Modules.{u, u} B S hS X.1 X.2) (d : ChartDiagram B S hS Y'.1 Y.1 g.hom)
    (s : ((modulePushforward B S hS f).obj K).val.obj (op d.V)) :
    ((moduleBaseChangeMap f g f' i comm).app K).val.app (op d.U)
        (modulePullbackUnitSection B S hS g ((modulePushforward B S hS f).obj K) d s) =
      modulePushforwardCounitApp B S hS g
          ((modulePullback B S hS i ⋙ modulePushforward B S hS f').obj K) d
        (((modulePushforward B S hS f).map
              ((modulePullbackAdjunction B S hS i).unit.app K) ≫
            (modulePushforwardSquareComparison B S hS i f' f g comm).app
              ((modulePullback B S hS i).obj K)).val.app (op d.V) s) := by
  have hu : modulePullbackUnitSection B S hS g ((modulePushforward B S hS f).obj K) d s =
      modulePushforwardCounitApp B S hS g
          ((modulePushforward B S hS f ⋙ modulePullback B S hS g).obj K) d
        (((modulePullbackAdjunction B S hS g).unit.app
          ((modulePushforward B S hS f).obj K)).val.app (op d.V) s) := rfl
  rw [hu, ← modulePushforwardCounitApp_map B S hS g
    ((moduleBaseChangeMap f g f' i comm).app K) d]
  refine congrArg (modulePushforwardCounitApp B S hS g
    ((modulePullback B S hS i ⋙ modulePushforward B S hS f').obj K) d) ?_
  exact (congrArg
    (fun a : (modulePushforward B S hS f).obj K ⟶
        (modulePushforward B S hS g).obj
          ((modulePushforward B S hS f').obj ((modulePullback B S hS i).obj K)) ↦
      a.val.app (op d.V) s)
    (unit_comp_modulePushforward_map_moduleBaseChangeMap B S hS i f' f g comm K)).symm

end AlgebraicGeometry.Space
