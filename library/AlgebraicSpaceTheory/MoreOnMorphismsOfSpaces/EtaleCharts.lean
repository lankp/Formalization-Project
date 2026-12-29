/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Gorenstein/EtaleCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AlgebraicGeometry.Spaces.Morphisms.Gorenstein.BaseChange
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CohenMacaulay.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.LocalProperties.EtaleLocalList
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Fibres

/-!
# Gorenstein morphisms of algebraic spaces and étale charts of the target

Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S` whose fibres are locally Noetherian.
Then `f` is Gorenstein exactly when it is flat and the fibres of its base change to one,
equivalently to every, étale scheme chart of `Y` are Gorenstein algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.isGorensteinAt_chart_iff`: Gorensteinness at a point is unchanged on
  passing between a morphism of algebraic spaces and the morphism of charts in a commuting
  square of étale charts over it.
* `AlgebraicGeometry.Space.isGorensteinAt_yoneda_iff`: for a morphism of represented presheaves
  with locally Noetherian fibres, Gorensteinness at a point of the source is Gorensteinness of
  the underlying morphism of schemes at the corresponding scheme point.
* `AlgebraicGeometry.Space.isGorenstein_yoneda_map_iff`: for a morphism of represented
  presheaves with locally Noetherian fibres, Gorensteinness is flatness together with
  Gorensteinness of all scheme-theoretic fibres.

## Implementation notes

Gorensteinness of schemes is local for the étale topology,
`AlgebraicGeometry.isGorenstein_isLocal_etale`, which is item (5) of Remark 03E7 and is taken
from `AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.LocalProperties.EtaleLocalList`. This
is the only
place where the Gorenstein case cannot reuse the Cohen–Macaulay route of Tag 036B, which goes
through syntomic locality.

Everything generic in the Cohen–Macaulay case, Tag 0E0W, is reused rather than repeated: the
fibre at a field-valued point of the target, the local Noetherianity hypothesis
`AlgebraicGeometry.Space.HasLocallyNoetherianFibers`, the comparison of the fibre over a chart
point with the scheme-theoretic fibre of a chart square
(`AlgebraicGeometry.Space.hasEtaleLocalProperty_fiberAt_iff`), and the existence of a surjective
étale scheme chart of the base change presented over the target chart. The three conditions then
reduce to Tag 0C05 for the morphism of schemes presenting the square, through the chart
description of Gorensteinness of Tag 0E14 recorded as
`AlgebraicGeometry.Space.isGorensteinAt_iff_chart`.

Unlike the Cohen–Macaulay case, the passage between a morphism of represented presheaves and the
underlying morphism of schemes needs no standing flatness hypothesis: flatness is one of the two
conjuncts of `AlgebraicGeometry.Space.IsGorensteinAt` and is transported by the chart criterion
along with the fibre condition.

## References

* [Stacks Project, Tag 0E15](https://stacks.math.columbia.edu/tag/0E15)
* [Stacks Project, Tag 0C05](https://stacks.math.columbia.edu/tag/0C05)
* [Stacks Project, Tag 0E13](https://stacks.math.columbia.edu/tag/0E13)
* [Stacks Project, Tag 0E14](https://stacks.math.columbia.edu/tag/0E14)
* [Stacks Project, Tag 0E0W](https://stacks.math.columbia.edu/tag/0E0W)
* [Stacks Project, Tag 034C](https://stacks.math.columbia.edu/tag/034C)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Pullbacks of presheaves on `BigFppfOver B S hS`, given directly: instance search for them
times out under Lean v4.35.0. -/
local instance (priority := high) hasPullbacks_presheaf_GorensteinEtaleCharts :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

local instance (priority := high) hasPullback_presheaf_GorensteinEtaleCharts
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  (hasPullbacks_presheaf_GorensteinEtaleCharts B S hS).has_limit _

/-! ### Charts of a morphism of algebraic spaces -/

/-- Gorensteinness at a point is unchanged on passing between a morphism of algebraic spaces and
the morphism of charts in a commuting square of étale charts over it. -/
theorem isGorensteinAt_chart_iff (f : X ⟶ Y)
    (U V : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X) (b : yoneda.obj V ⟶ Y) (h : U ⟶ V)
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (comm : a ≫ f = yoneda.map h ≫ b)
    (hc : ∀ y : (BigFppfOver.toScheme B S hS).obj V,
      IsLocallyNoetherian (((BigFppfOver.toScheme B S hS).map h).fiber y))
    (p : FieldValuedPoint B S hS (yoneda.obj U)) (t : Spec (.of p.carrier)) :
    IsGorensteinAt B S hS (yoneda.map h) (p.class B S hS (yoneda.obj U)) ↔
      IsGorensteinAt B S hS f
        (pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U))) := by
  let cf : EtaleChartAtPoint B S hS f
      (pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U))) :=
    { U := U, V := V, a := a, b := b, h := h, a_etale := ha, b_etale := hb
      comm := comm.symm, representative := p, point := t, maps_to := rfl }
  exact (isGorensteinAt_iff_chart B S hS (yoneda.map h) _
      (etaleChartAtPointOfId B S hS U V h p t) hc).trans
    (isGorensteinAt_iff_chart B S hS f _ cf hc).symm

/-- For a morphism of represented presheaves with locally Noetherian fibres, Gorensteinness at a
point of the source is Gorensteinness of the underlying morphism of schemes at the corresponding
scheme point. -/
theorem isGorensteinAt_yoneda_iff (U V : BigFppfOver B S hS) (h : U ⟶ V)
    (hf : ∀ y : (BigFppfOver.toScheme B S hS).obj V,
      IsLocallyNoetherian (((BigFppfOver.toScheme B S hS).map h).fiber y))
    (p : FieldValuedPoint B S hS (yoneda.obj U)) :
    IsGorensteinAt B S hS (yoneda.map h) (p.class B S hS (yoneda.obj U)) ↔
      Scheme.Hom.IsGorensteinAt ((BigFppfOver.toScheme B S hS).map h) hf
        (schemePoint B S hS U p) :=
  isGorensteinAt_iff_chart B S hS (yoneda.map h) _
    (etaleChartAtPointOfId B S hS U V h p (IsLocalRing.closedPoint p.carrier)) hf

/-- For a morphism of represented presheaves with locally Noetherian fibres, Gorensteinness is
flatness of the underlying morphism of schemes together with Gorensteinness of all of its
scheme-theoretic fibres. -/
theorem isGorenstein_yoneda_map_iff (U V : BigFppfOver B S hS) (h : U ⟶ V)
    (hf : ∀ y : (BigFppfOver.toScheme B S hS).obj V,
      IsLocallyNoetherian (((BigFppfOver.toScheme B S hS).map h).fiber y)) :
    IsGorenstein B S hS (yoneda.map h) ↔
      Flat ((BigFppfOver.toScheme B S hS).map h) ∧
        ∀ y : (BigFppfOver.toScheme B S hS).obj V,
          _root_.AlgebraicGeometry.IsGorenstein
            (((BigFppfOver.toScheme B S hS).map h).fiber y) := by
  have key (x : (BigFppfOver.toScheme B S hS).obj U) :
      IsGorensteinAt B S hS (yoneda.map h)
        ((schemePointRepresentative B S hS U x).class B S hS (yoneda.obj U)) ↔
      Scheme.Hom.IsGorensteinAt ((BigFppfOver.toScheme B S hS).map h) hf x := by
    have hiff := isGorensteinAt_yoneda_iff B S hS U V h hf
      (schemePointRepresentative B S hS U x)
    rwa [schemePointRepresentative_point B S hS U x] at hiff
  refine ⟨fun hg => (Scheme.Hom.isGorenstein_iff_flat_and_isGorenstein_fiber _ hf).mp
    fun x => (key x).mp (hg _), fun hg z => Quot.inductionOn z fun p => ?_⟩
  have h1 := (key ((BigFppfOver.toScheme B S hS).map p.value
    (IsLocalRing.closedPoint p.carrier))).mpr
    ((Scheme.Hom.isGorenstein_iff_flat_and_isGorenstein_fiber _ hf).mpr hg _)
  rwa [schemePointRepresentative_class B S hS U p] at h1

/-! ### The equivalent conditions -/

/-- A Gorenstein morphism of algebraic spaces is flat. -/
theorem isFlat_of_isGorenstein (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hg : IsGorenstein B S hS f) :
    IsFlat B S hS f :=
  ((isFlat_tfae B S hS hX hY f).out 2 1).mp fun x => (hg x).1

end Space

end AlgebraicGeometry

end
