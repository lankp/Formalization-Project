/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleChartDiagramSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.FlatteningStratification.AffineFlatness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAllPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModulePointChartIndependence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartDiagramBaseChangeComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSourceModuleFMapCompDischarge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FittingIdealPullback
public import Preliminaries.CommutativeAlgebra.MilnorPatching.BaseChangeGlueing

/-!
# Sections of modules over a diagram of affine étale charts, as semilinear maps

Sections of inverse and direct images over a diagram of étale charts `d : U ⟶ V` over a
morphism `f : X ⟶ Y` of algebraic spaces, read as maps semilinear over the pullback of regular
functions `𝒪_Y(V) ⟶ 𝒪_X(U)`, and flatness over `Y` read on the sections over such diagrams.

## Main results

* `AlgebraicGeometry.Space.modulePullbackChartSectionₛₗ`,
  `AlgebraicGeometry.Space.modulePushforwardCounitAppₛₗ`: the chart section of an inverse image
  and the chart projection of a direct image, as semilinear maps.
* `AlgebraicGeometry.Space.isBaseChangeAlong_modulePullbackChartSectionₛₗ`: over affine charts
  the sections of the inverse image of a quasi-coherent module are a base change.
* `AlgebraicGeometry.Space.counit_app_modulePullbackChartSection`: the counit of `f^* ⊣ f_*` on
  chart sections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- The chart component of the unit of `f^* ⊣ f_*`, as a map of sections semilinear over the
pullback of regular functions along the vertical morphism of the chart diagram. -/
def modulePullbackChartSectionₛₗ (M : Modules.{u, u} B S hS Y.1 Y.2)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    M.val.obj (op d.V) →ₛₗ[chartDiagramRestrict B S hS f d]
      ((modulePullback B S hS f).obj M).val.obj (op d.U) where
  toFun := modulePullbackChartSection B S hS f M d
  map_add' := modulePullbackChartSection_add B S hS f M d
  map_smul' := modulePullbackChartSection_smul B S hS f M d

/-- **Over a diagram of affine charts the sections of the inverse image of a quasi-coherent
module are the base change of the sections.** -/
theorem isBaseChangeAlong_modulePullbackChartSectionₛₗ (M : Modules.{u, u} B S hS Y.1 Y.2)
    (hM : M.IsQuasicoherentOnSite) (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj d.U))
    (hV : IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj d.V)) :
    MilnorPatching.IsBaseChangeAlong (chartDiagramRestrict B S hS f d)
      (modulePullbackChartSectionₛₗ B S hS f M d) :=
  bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite B S hS f M hM d hU hV

/-- The chart projection of a direct image, as a map of sections semilinear over the pullback of
regular functions along the vertical morphism of the chart diagram. -/
def modulePushforwardCounitAppₛₗ (F : Modules.{u, u} B S hS X.1 X.2)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    ((modulePushforward B S hS f).obj F).val.obj (op d.V) →ₛₗ[chartDiagramRestrict B S hS f d]
      F.val.obj (op d.U) where
  toFun := modulePushforwardCounitApp B S hS f F d
  map_add' := modulePushforwardCounitApp_add B S hS f F d
  map_smul' := modulePushforwardCounitApp_smul B S hS f F d

/-- **The counit of `f^* ⊣ f_*` on a chart section is the chart projection**: for a section `y`
of `f_*N` over the chart of `Y`, the counit `f^*f_*N ⟶ N` carries the chart section of `y` to the
chart projection of `y`. -/
theorem counit_app_modulePullbackChartSection (N : Modules.{u, u} B S hS X.1 X.2)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (y : ((modulePushforward B S hS f).obj N).val.obj (op d.V)) :
    ((modulePullbackAdjunction B S hS f).counit.app N).val.app (op d.U)
        (modulePullbackChartSection B S hS f ((modulePushforward B S hS f).obj N) d y) =
      modulePushforwardCounitApp B S hS f N d y := by
  rw [← modulePullbackUnitSection_eq_modulePullbackChartSection]
  change ((modulePullbackAdjunction B S hS f).counit.app N).val.app (op d.U)
      (modulePushforwardCounitApp B S hS f _ d
        (((modulePullbackAdjunction B S hS f).unit.app _).val.app (op d.V) y)) = _
  rw [← modulePushforwardCounitApp_map]
  congr 1
  exact congrArg (fun φ => φ.val.app (op d.V) y)
    ((modulePullbackAdjunction B S hS f).right_triangle_components N)

end AlgebraicGeometry.Space

end
