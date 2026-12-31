/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartSchemePoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.LargeFieldPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite

/-!
# Points of an étale chart as points of the algebraic space

Let $U$ be an étale chart of a presheaf $F$ on the big fppf site of $S$. A point $x$ of the scheme
of $U$ gives the point of $F$ represented by $Spec κ(x) → U → F$.

## Main definitions

* `AlgebraicGeometry.Space.chartSchemeFieldValuedPoint`: the field-valued point of $F$ given by a
  point of the scheme of $U$.
* `AlgebraicGeometry.Space.chartSchemeToPoints`: the map from the points of the scheme of $U$ to the
  points of $F$.

## Main results

* `AlgebraicGeometry.Space.chartSchemeToPoints_eq_pointsMap_pointsEquivScheme_symm`: this map is the
  map on points of $U → F$, up to the bijection `AlgebraicGeometry.Space.pointsEquivScheme` between
  the points of a scheme and those of the algebraic space it represents.
* `AlgebraicGeometry.Space.chartSchemeToPoints_map`: it is compatible with morphisms of étale
  charts.

## References

* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The point of `AlgebraicGeometry.Space.toSchemeFieldValuedPoint` is the point of the
scheme of `A` given by the field-valued point. -/
theorem point_schemeFieldPoint (A : BigFppfOver B S hS)
    (p : FieldValuedPoint B S hS (yoneda.obj A)) :
    (AlgebraicGeometry.Space.toSchemeFieldValuedPoint B S hS _ p).point = schemePoint B S hS A p :=
  rfl

/-- The field-valued point $Spec κ(x) → A$ lies over `x`. -/
theorem pointsToScheme_class_canonicalSiteFieldPoint (A : BigFppfOver B S hS)
    (x : (BigFppfOver.toScheme B S hS).obj A) :
    pointsToScheme B S hS A
        ((canonicalSiteFieldPoint B S hS A x).class B S hS (yoneda.obj A)) = x :=
  canonicalSiteFieldPoint_point B S hS A x

/-- The field-valued point $Spec κ(x) → U → F$ of `F` given by a point `x` of the scheme of an étale
chart `U`. -/
noncomputable def chartSchemeFieldValuedPoint (U : SmallEtale B S hS F)
    (x : chartScheme U) : FieldValuedPoint B S hS F :=
  FieldValuedPoint.map B S hS (yoneda.obj ((SmallEtale.toOver B S hS F).obj U)) U.obj.hom
    (canonicalSiteFieldPoint B S hS ((SmallEtale.toOver B S hS F).obj U) x)

/-- The point of `F` given by a point of the scheme of an étale chart. -/
noncomputable def chartSchemeToPoints (U : SmallEtale B S hS F) (x : chartScheme U) :
    points B S hS F :=
  (chartSchemeFieldValuedPoint B S hS F U x).class B S hS F

/-- The point of `F` given by `x` is the image of the class of $Spec κ(x) → U$ under the map on
points of the chart. -/
theorem chartSchemeToPoints_eq_pointsMap (U : SmallEtale B S hS F) (x : chartScheme U) :
    chartSchemeToPoints B S hS F U x =
      pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS F).obj U)) U.obj.hom
        ((canonicalSiteFieldPoint B S hS ((SmallEtale.toOver B S hS F).obj U) x).class B S hS
          (yoneda.obj ((SmallEtale.toOver B S hS F).obj U))) :=
  rfl

/-- The map from the points of the scheme of `U` to those of `F` is the map on points of the chart
after the inverse of the bijection between the points of the scheme and those of the space it
represents. -/
theorem chartSchemeToPoints_eq_pointsMap_pointsEquivScheme_symm (U : SmallEtale B S hS F)
    (x : chartScheme U) :
    chartSchemeToPoints B S hS F U x =
      pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS F).obj U)) U.obj.hom
        ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS F).obj U)).symm x) := by
  rw [chartSchemeToPoints_eq_pointsMap]
  refine congrArg _ ((Equiv.eq_symm_apply _).2 ?_)
  exact pointsToScheme_class_canonicalSiteFieldPoint B S hS _ x

/-- A morphism `σ` of the big fppf site over $S$ sends the class of $Spec κ(x)$ to that of $Spec
κ(σ(x))$. -/
theorem pointsMap_yoneda_map_class_canonicalSiteFieldPoint {A A' : BigFppfOver B S hS}
    (σ : A' ⟶ A) (x : (BigFppfOver.toScheme B S hS).obj A') :
    pointsMap B S hS (yoneda.obj A') (yoneda.map σ)
        ((canonicalSiteFieldPoint B S hS A' x).class B S hS (yoneda.obj A')) =
      (canonicalSiteFieldPoint B S hS A
        ((BigFppfOver.toScheme B S hS).map σ x)).class B S hS (yoneda.obj A) := by
  rw [pointsMap_class]
  refine (canonicalSiteFieldPoint_class_eq B S hS A _ _ ?_).symm
  rw [point_schemeFieldPoint, schemePoint_map_yoneda, ← point_schemeFieldPoint]
  exact congrArg ((BigFppfOver.toScheme B S hS).map σ)
    (canonicalSiteFieldPoint_point B S hS A' x)

/-- For a morphism `g` of étale charts, `x` and its image under `g` give the same point of `F`. -/
theorem chartSchemeToPoints_map {U V : SmallEtale B S hS F} (g : V ⟶ U)
    (x : chartScheme V) :
    chartSchemeToPoints B S hS F U
        ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map g) x) =
      chartSchemeToPoints B S hS F V x := by
  have htri : yoneda.map ((SmallEtale.toOver B S hS F).map g) ≫ U.obj.hom = V.obj.hom :=
    ((SmallEtale.inclusion B S hS F).map g).w
  have h3 := congrFun (pointsMap_comp B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS F).obj V))
      (yoneda.map ((SmallEtale.toOver B S hS F).map g)) U.obj.hom)
    ((canonicalSiteFieldPoint B S hS ((SmallEtale.toOver B S hS F).obj V) x).class B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS F).obj V)))
  rw [htri] at h3
  rw [chartSchemeToPoints_eq_pointsMap, chartSchemeToPoints_eq_pointsMap,
    ← pointsMap_yoneda_map_class_canonicalSiteFieldPoint B S hS
      ((SmallEtale.toOver B S hS F).map g) x]
  exact h3.symm

end AlgebraicGeometry.Space

end
