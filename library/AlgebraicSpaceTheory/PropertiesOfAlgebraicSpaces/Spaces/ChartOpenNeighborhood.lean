/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartOpenNeighborhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import SchemeTheory.Varieties.Geometrically.Reduced
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RegularSections

/-!
# Opens of the chart of an étale neighbourhood

## Main definitions

* `AlgebraicGeometry.Space.chartOpenLift`: the lift of a geometric point to an open of the chart
  that contains its image.
* `AlgebraicGeometry.Space.chartOpenPoint`: the lift of the geometric point to an open of the chart,
  as a morphism over the base.
* `AlgebraicGeometry.Space.chartOpenNeighborhood`: an open of the chart that contains the point, as
  an étale neighbourhood.
* `AlgebraicGeometry.Space.chartOpenNeighborhoodHom`: the inclusion of an open of the chart, as a
  morphism of étale neighbourhoods.

## Main results

* `AlgebraicGeometry.Space.chartOpenLift_comp`: the lift to an open of the chart is compatible with
  the inclusion.
-/

@[expose] public section

open CategoryTheory IsLocalRing Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {x : GeometricPoint B S hS X}

/-- The lift of a geometric point to an open of the chart that contains its image. -/
noncomputable def chartOpenLift (V : SmallEtaleNeighborhood x)
    (W : (chartScheme V.chart).Opens) (hw : chartPoint B S hS X V ∈ W) :
    (chartGeometricPoint V).source ⟶ W.toScheme :=
  IsOpenImmersion.lift W.ι (chartGeometricPoint V).hom (by
    rintro _ ⟨z, rfl⟩
    have hz : z = closedPoint (chartGeometricPoint V).residueField := Subsingleton.elim _ _
    subst z
    exact ⟨⟨_, hw⟩, rfl⟩)

/-- The lift to an open of the chart is compatible with the inclusion. -/
theorem chartOpenLift_comp (V : SmallEtaleNeighborhood x)
    (W : (chartScheme V.chart).Opens) (hw : chartPoint B S hS X V ∈ W) :
    chartOpenLift B S hS V W hw ≫ W.ι = (chartGeometricPoint V).hom :=
  IsOpenImmersion.lift_fac _ _ _

/-- The lift of the geometric point to an open of the chart, as a morphism over the base. -/
noncomputable def chartOpenPoint (V : SmallEtaleNeighborhood x)
    (W : (chartScheme V.chart).Opens) (hw : chartPoint B S hS X V ∈ W) :
    x.val.siteObject ⟶ chartOpenOver B S hS V.chart W :=
  Over.homMk (ObjectProperty.homMk (chartOpenLift B S hS V W hw)) (by
    apply ObjectProperty.hom_ext
    change chartOpenLift B S hS V W hw ≫ W.ι ≫ _ = _
    rw [← Category.assoc, chartOpenLift_comp]
    exact congrArg (fun a ↦ a.hom) V.point.w)

/-- The morphism `chartOpenPoint` is compatible with the inclusion. -/
theorem chartOpenPoint_comp_ι (V : SmallEtaleNeighborhood x)
    (W : (chartScheme V.chart).Opens) (hw : chartPoint B S hS X V ∈ W) :
    chartOpenPoint B S hS V W hw ≫ chartOpenOverι B S hS V.chart W = V.point := by
  apply Over.OverMorphism.ext
  apply ObjectProperty.hom_ext
  exact chartOpenLift_comp B S hS V W hw

/-- An open of the chart that contains the point, as an étale neighbourhood. -/
noncomputable def chartOpenNeighborhood (V : SmallEtaleNeighborhood x)
    (W : (chartScheme V.chart).Opens) (hw : chartPoint B S hS X V ∈ W) :
    SmallEtaleNeighborhood x where
  chart := (chartOpens B S hS V.chart).obj W
  point := chartOpenPoint B S hS V W hw
  point_comp := by
    change V.chart.obj.hom.app _
      (chartOpenPoint B S hS V W hw ≫ chartOpenOverι B S hS V.chart W) = _
    rw [chartOpenPoint_comp_ι]
    exact V.point_comp

/-- The point of `chartOpenNeighborhood` is compatible with the inclusion. -/
theorem chartOpenNeighborhood_point_comp (V : SmallEtaleNeighborhood x)
    (W : (chartScheme V.chart).Opens) (hw : chartPoint B S hS X V ∈ W) :
    (chartOpenNeighborhood B S hS V W hw).point ≫ chartOpenOverι B S hS V.chart W =
      V.point :=
  chartOpenPoint_comp_ι B S hS V W hw

/-- The inclusion of an open of the chart, as a morphism of étale neighbourhoods. -/
noncomputable def chartOpenNeighborhoodHom (V : SmallEtaleNeighborhood x)
    (W : (chartScheme V.chart).Opens) (hw : chartPoint B S hS X V ∈ W) :
    chartOpenNeighborhood B S hS V W hw ⟶ V where
  hom := ObjectProperty.homMk (CostructuredArrow.homMk (chartOpenOverι B S hS V.chart W) rfl)
  point_comp := chartOpenNeighborhood_point_comp B S hS V W hw

end AlgebraicGeometry.Space

end
