/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricPointNeighborhoodLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage

/-!
# Lifting neighbourhoods of the image of a geometric point

## Main results

* `AlgebraicGeometry.Space.exists_smallEtaleNeighborhood_lift`: an étale neighbourhood of the image
  of a geometric point lifts to the source.

## References

* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `f : F ⟶ G` be a morphism and `x` a geometric point of `F`. For étale neighbourhoods `N` of
`x` and `V` of the image of `x` there is an étale neighbourhood of `x` over `N` with a morphism to
`V` over `f`. -/
theorem exists_smallEtaleNeighborhood_lift (f : F ⟶ G) {x : GeometricPoint B S hS F}
    (N : SmallEtaleNeighborhood x) (V : SmallEtaleNeighborhood (geometricPointMap f x)) :
    ∃ (U : SmallEtaleNeighborhood x) (_ : U ⟶ N) (g : U.chart.obj.left ⟶ V.chart.obj.left),
      U.chart.obj.hom ≫ f = yoneda.map g ≫ V.chart.obj.hom ∧ U.point ≫ g = V.point := by
  let r := V.chart.property.rep
  let q : yoneda.obj N.chart.obj.left ⟶ G := N.chart.obj.hom ≫ f
  let g : r.pullback q ⟶ V.chart.obj.left := yoneda.preimage (r.fst q)
  have hg : yoneda.map g = r.fst q := yoneda.map_preimage _
  let pointV : x.val.siteObject ⟶ V.chart.obj.left := V.point
  let pointN : x.val.siteObject ⟶ N.chart.obj.left := N.point
  have hbase : yoneda.map pointV ≫ V.chart.obj.hom = yoneda.map pointN ≫ q := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
    exact V.point_comp.trans (congrArg (f.app (Opposite.op x.val.siteObject)) N.point_comp).symm
  let point : x.val.siteObject ⟶ r.pullback q := r.lift (yoneda.map pointV) pointN hbase
  have hs : point ≫ r.snd q = pointN := r.lift_snd _ _ hbase
  have hpoint : point ≫ g = pointV := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hg]
    exact r.lift_fst _ _ hbase
  let U : SmallEtaleNeighborhood x :=
    { chart := ⟨CostructuredArrow.mk (yoneda.map (r.snd q) ≫ N.chart.obj.hom),
        etale_comp_of_scheme B S hS (r.snd q) N.chart.obj.hom
          (V.chart.property.property_snd q) N.chart.property⟩
      point := point
      point_comp :=
        (congrArg (N.chart.obj.hom.app (Opposite.op x.val.siteObject)) hs).trans N.point_comp }
  refine ⟨U, ⟨ObjectProperty.homMk (CostructuredArrow.homMk (r.snd q) rfl), hs⟩, g, ?_, hpoint⟩
  change (yoneda.map (r.snd q) ≫ N.chart.obj.hom) ≫ f = yoneda.map g ≫ V.chart.obj.hom
  rw [Category.assoc, hg]
  exact (r.w q).symm

end AlgebraicGeometry.Space

end
