/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricPointNeighborhoodLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage

/-!
# Lifting a neighbourhood of the image of a geometric point

Let `f : F ⟶ G` be a morphism of algebraic spaces and `x` a geometric point of `F`.  Every small
étale neighbourhood `V` of `f ∘ x` is the target of a commuting diagram of pointed étale charts
over `f` whose source is a small étale neighbourhood of `x` (the base change of the chart of `V`),
and along such a diagram the homomorphism of étale local rings of Stacks 04NG sends the germ of a
regular function to the germ of its pullback.

This is the statement the stalkwise proof of Stacks 0AF0 needs to compare, at a point `ȳ` of
`f⁻¹Z`, the images in `𝒪_{Y, ȳ}` of the generators of the stalk of the ideal of `Z` with germs
of functions on charts of `Y`.  The construction is the one inside the proof of Stacks 04NG
(`AlgebraicGeometry.Space.existsUnique_etaleLocalRingMap`), where it is private.

## Main results

* `AlgebraicGeometry.Space.exists_smallEtaleNeighborhood_lift`: the lift.

## References

* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **A small étale neighbourhood of the image of a geometric point lifts.**  Given a small étale
neighbourhood `V` of `f ∘ x` and one, `N`, of `x`, the base change of the chart of `V` along the
chart of `N` is a small étale neighbourhood `U` of `x` lying over both, compatibly with `f`. -/
theorem exists_smallEtaleNeighborhood_lift (f : F ⟶ G) {x : GeometricPoint B S hS F}
    (N : SmallEtaleNeighborhood x) (V : SmallEtaleNeighborhood (geometricPointMap f x)) :
    ∃ (U : SmallEtaleNeighborhood x) (_ : U ⟶ N) (g : U.chart.obj.left ⟶ V.chart.obj.left),
      U.chart.obj.hom ≫ f = yoneda.map g ≫ V.chart.obj.hom ∧ U.point ≫ g = V.point := by
  set q : yoneda.obj N.chart.obj.left ⟶ G := N.chart.obj.hom ≫ f with hq
  set s : V.chart.property.rep.pullback q ⟶ N.chart.obj.left := V.chart.property.rep.snd q
  have sq : IsPullback (V.chart.property.rep.fst q) (yoneda.map s) V.chart.obj.hom q :=
    V.chart.property.rep.isPullback q
  set g : V.chart.property.rep.pullback q ⟶ V.chart.obj.left :=
    yoneda.preimage (V.chart.property.rep.fst q)
  have hg : yoneda.map g = V.chart.property.rep.fst q := yoneda.map_preimage _
  have hchart : IsEtaleChart B S hS F
      (CostructuredArrow.mk (yoneda.map s ≫ N.chart.obj.hom)) :=
    etale_comp_of_scheme B S hS s N.chart.obj.hom
      (V.chart.property.property_snd q) N.chart.property
  set pointV : x.val.siteObject ⟶ V.chart.obj.left := V.point
  have hbase : yoneda.map pointV ≫ V.chart.obj.hom = yoneda.map N.point ≫ q := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
    change V.chart.obj.hom.app (Opposite.op x.val.siteObject) V.point =
      f.app (Opposite.op x.val.siteObject)
        (N.chart.obj.hom.app (Opposite.op x.val.siteObject) N.point)
    rw [N.point_comp]
    exact V.point_comp
  set pointR : x.val.siteObject ⟶ V.chart.property.rep.pullback q :=
    yoneda.preimage (sq.lift (yoneda.map pointV) (yoneda.map N.point) hbase)
  have hmapR : yoneda.map pointR = sq.lift (yoneda.map pointV) (yoneda.map N.point) hbase :=
    yoneda.map_preimage _
  have hrs : pointR ≫ s = N.point := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hmapR]
    exact sq.lift_snd (yoneda.map pointV) (yoneda.map N.point) hbase
  have hrg : pointR ≫ g = V.point := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hmapR, hg]
    exact sq.lift_fst (yoneda.map pointV) (yoneda.map N.point) hbase
  have hpc : (yoneda.map s ≫ N.chart.obj.hom).app (Opposite.op x.val.siteObject) pointR =
      x.val.value := by
    rw [show (yoneda.map s ≫ N.chart.obj.hom).app (Opposite.op x.val.siteObject) pointR =
        N.chart.obj.hom.app (Opposite.op x.val.siteObject) (pointR ≫ s) by simp, hrs]
    exact N.point_comp
  let U : SmallEtaleNeighborhood x :=
    { chart := ⟨CostructuredArrow.mk (yoneda.map s ≫ N.chart.obj.hom), hchart⟩
      point := pointR
      point_comp := hpc }
  refine ⟨U, ⟨ObjectProperty.homMk (CostructuredArrow.homMk s rfl), hrs⟩, g, ?_, hrg⟩
  change (yoneda.map s ≫ N.chart.obj.hom) ≫ f = yoneda.map g ≫ V.chart.obj.hom
  rw [Category.assoc, ← hq, ← sq.w, hg]

end AlgebraicGeometry.Space

end
