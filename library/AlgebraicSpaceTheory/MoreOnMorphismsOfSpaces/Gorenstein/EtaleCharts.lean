/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Gorenstein/EtaleCharts.lean,
BaseChange.lean, Locus.lean, BaseLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CartesianEtaleCharts
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.Morphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.BaseChangeLocus
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Composition
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Syntomic

/-!
# Gorenstein morphisms of algebraic spaces on étale charts

A morphism of algebraic spaces is Gorenstein at a point if and only if the morphism of schemes on an
étale chart at the point is.  The base change of Gorenstein morphisms of algebraic spaces follows
from that of schemes.

## Main results

* `isGorensteinAt_iff_chart`, `isGorensteinAt_chart_iff`: the property on a chart.
* `isGorensteinAt_yoneda_iff`, `isGorenstein_yoneda_map_iff`: the property for a morphism of
  schemes.
* `isGorensteinAt_iff_of_isPullback`, `isGorenstein_of_isPullback`: base change.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0E14, 0E19
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A morphism of schemes with locally Noetherian fibres is Gorenstein at a point if and only if it
is flat there and its morphism of germs has a Gorenstein fibre. -/
private theorem isGorensteinAt_iff_germ {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) (x : X) :
    Scheme.Hom.IsGorensteinAt f hf x ↔
      IsFlatAt f.toLRSHom.toShHom x ∧
        HasGorensteinFiberLocalRing (MorphismOfGerms.ofSchemeHom f x) := by
  have : IsLocallyNoetherian (f.fiber (f x)) := hf (f x)
  rw [hasGorensteinFiberLocalRing_ofSchemeHom_iff_of_isNoetherianRing]

/-- In a cartesian square of schemes, the base change of a flat morphism `f` locally of finite type
is Gorenstein at a point if and only if `f` is Gorenstein at the image of the point. -/
private theorem isGorensteinAt_iff_of_isPullback_scheme {X Y X' Y' : Scheme.{u}} {g' : X' ⟶ X}
    {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g) [Flat f]
    [LocallyOfFiniteType f] (hf : ∀ y, IsLocallyNoetherian (f.fiber y))
    (hf' : ∀ y, IsLocallyNoetherian (f'.fiber y)) (x : X') :
    Scheme.Hom.IsGorensteinAt f' hf' x ↔ Scheme.Hom.IsGorensteinAt f hf (g' x) := by
  have hp := Scheme.Hom.setOf_isGorensteinAt_pullback_eq_preimage_of_locallyOfFiniteType f g
  obtain ⟨e, rfl, rfl⟩ : ∃ e : X' ≅ pullback f g,
      e.hom ≫ pullback.fst f g = g' ∧ e.hom ≫ pullback.snd f g = f' :=
    ⟨sq.isoPullback, sq.isoPullback_hom_fst, sq.isoPullback_hom_snd⟩
  have hs := syntomic_of_isOpenImmersion e.hom
  have hn := isLocallyNoetherian_fiber_of_syntomic hs
  rw [Scheme.Hom.comp_apply]
  refine Iff.trans ⟨fun H ↦ ?_, fun H ↦ ?_⟩ (Set.ext_iff.mp hp (e.hom x))
  · exact Scheme.Hom.isGorensteinAt_right_of_comp _ _ hn
      (isLocallyNoetherian_fiber_of_locallyOfFiniteType _) hf' x H (Flat.stalkMap e.hom x)
  · exact Scheme.Hom.isGorensteinAt_comp _ _ hn
      (isLocallyNoetherian_fiber_of_locallyOfFiniteType _) hf' x (isGorenstein_of_syntomic _ hs x) H

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism of algebraic spaces is Gorenstein at `x` if and only if the morphism of schemes on an
étale chart at `x` is Gorenstein at the point of the chart. -/
theorem isGorensteinAt_iff_chart (f : X ⟶ Y) (x : points B S hS X)
    (c : EtaleChartAtPoint B S hS f x)
    (hc : ∀ y, IsLocallyNoetherian (((BigFppfOver.toScheme B S hS).map c.h).fiber y)) :
    IsGorensteinAt B S hS f x ↔
      Scheme.Hom.IsGorensteinAt ((BigFppfOver.toScheme B S hS).map c.h) hc
        (c.sourcePoint B S hS) := by
  rw [isGorensteinAt_iff_germ]
  exact ((holdsOnEveryEtaleChartAtPoint_iff_of_chart B S hS _
    MorphismOfGerms.isEtaleLocalOnSourceAndTarget_isFlat f x c).trans
      (MorphismOfGerms.isFlat_ofSchemeHom_iff _ _)).and
    (holdsOnEveryEtaleChartAtPoint_iff_of_chart B S hS _
      hasGorensteinFiberLocalRing_isEtaleLocalOnSourceAndTarget f x c)

/-- Let `h : U ⟶ V` be a morphism of étale charts of `f : X ⟶ Y`.  Then `h` is Gorenstein at a point
if and only if `f` is Gorenstein at its image. -/
theorem isGorensteinAt_chart_iff (f : X ⟶ Y) (U V : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X)
    (b : yoneda.obj V ⟶ Y) (h : U ⟶ V)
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
        (pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U))) :=
  (isGorensteinAt_iff_chart B S hS _ _ (etaleChartAtPointOfId B S hS U V h p t) hc).trans
    (isGorensteinAt_iff_chart B S hS f _ ⟨U, V, a, b, h, ha, hb, comm.symm, p, t, rfl⟩ hc).symm

/-- A morphism of schemes with locally Noetherian fibres is Gorenstein at a point as a morphism of
algebraic spaces if and only if it is Gorenstein there as a morphism of schemes. -/
theorem isGorensteinAt_yoneda_iff (U V : BigFppfOver B S hS) (h : U ⟶ V)
    (hf : ∀ y : (BigFppfOver.toScheme B S hS).obj V,
      IsLocallyNoetherian (((BigFppfOver.toScheme B S hS).map h).fiber y))
    (p : FieldValuedPoint B S hS (yoneda.obj U)) :
    IsGorensteinAt B S hS (yoneda.map h) (p.class B S hS (yoneda.obj U)) ↔
      Scheme.Hom.IsGorensteinAt ((BigFppfOver.toScheme B S hS).map h) hf (schemePoint B S hS U p) :=
  isGorensteinAt_iff_chart B S hS _ _
    (etaleChartAtPointOfId B S hS U V h p (IsLocalRing.closedPoint p.carrier)) hf

/-- A morphism of schemes with locally Noetherian fibres is Gorenstein as a morphism of algebraic
spaces if and only if it is flat with Gorenstein fibres. -/
theorem isGorenstein_yoneda_map_iff (U V : BigFppfOver B S hS) (h : U ⟶ V)
    (hf : ∀ y : (BigFppfOver.toScheme B S hS).obj V,
      IsLocallyNoetherian (((BigFppfOver.toScheme B S hS).map h).fiber y)) :
    IsGorenstein B S hS (yoneda.map h) ↔
      Flat ((BigFppfOver.toScheme B S hS).map h) ∧
        ∀ y : (BigFppfOver.toScheme B S hS).obj V,
          _root_.AlgebraicGeometry.IsGorenstein
            (((BigFppfOver.toScheme B S hS).map h).fiber y) := by
  rw [← Scheme.Hom.isGorenstein_iff_flat_and_isGorenstein_fiber _ hf]
  refine ⟨fun hg x ↦ ?_, fun hg z ↦ Quot.inductionOn z fun p ↦
    (isGorensteinAt_yoneda_iff B S hS U V h hf p).mpr (hg _)⟩
  have hx := (isGorensteinAt_yoneda_iff B S hS U V h hf
    (schemePointRepresentative B S hS U x)).mp (hg _)
  rwa [schemePointRepresentative_point B S hS U x] at hx

/-- A Gorenstein morphism of algebraic spaces is flat. -/
theorem isFlat_of_isGorenstein (f : X ⟶ Y) (hf : IsGorenstein B S hS f) : IsFlat B S hS f :=
  (isFlat_iff_forall_isFlatAt B S hS f).mpr fun x ↦ (hf x).1

/-- Let `q : W ⟶ Y'` be the base change of a flat morphism `f : X ⟶ Y` of algebraic spaces that is
locally of finite presentation.  Then `q` is Gorenstein at a point of `W` if and only if `f` is
Gorenstein at its image in `X`. -/
@[stacks 0E19 "base change of the Gorenstein locus"]
theorem isGorensteinAt_iff_of_isPullback {X Y Y' : AlgebraicSpaces B S hS}
    {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : W ⟶ X.1} {q : W ⟶ Y'.1} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (sq : IsPullback p q f.hom g.hom) (hf : IsFlat B S hS f.hom)
    (hf' : IsLocallyOfFinitePresentation B S hS f.hom) (w : points B S hS W) :
    IsGorensteinAt B S hS q w ↔ IsGorensteinAt B S hS f.hom (pointsMap B S hS W p w) := by
  obtain ⟨U, V, U', V', h, k, r, h', a, b, a', b', hsq, hh, -, hh', hr, ha, hb, ha', hb', hs⟩ :=
    exists_etale_charts_of_isPullback B S hS f g sq
  have : Flat ((BigFppfOver.toScheme B S hS).map h) := hf U V a b h ha hb hh
  have : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map h) :=
    hf' U V a b h ha hb hh
  have : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map h') :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq inferInstance
  obtain ⟨z, rfl⟩ := isSurjective_of_presheafSurjective B S hS a' hs w
  induction z using Quot.inductionOn with | _ t =>
  have hw : pointsMap B S hS _ a
      ((t.map B S hS _ (yoneda.map r)).class B S hS (yoneda.obj U)) =
        pointsMap B S hS W p (pointsMap B S hS _ a' (t.class B S hS (yoneda.obj U'))) := by
    rw [← pointsMap_comp_apply, hr]
    exact (pointsMap_comp_apply B S hS (yoneda.map r) a (t.class B S hS _)).symm
  let x := IsLocalRing.closedPoint t.carrier
  refine (isGorensteinAt_iff_chart B S hS q _ ⟨U', V', a', b', h', ha', hb', hh', t, x, rfl⟩
    (isLocallyNoetherian_fiber_of_locallyOfFinitePresentation _)).trans ?_
  refine (isGorensteinAt_iff_of_isPullback_scheme hsq
    (isLocallyNoetherian_fiber_of_locallyOfFinitePresentation _) _ _).trans ?_
  refine Iff.trans ?_ (isGorensteinAt_iff_chart B S hS f.hom _
    ⟨U, V, a, b, h, ha, hb, hh, t.map B S hS _ (yoneda.map r), x, hw⟩
    (isLocallyNoetherian_fiber_of_locallyOfFinitePresentation _)).symm
  have hx : (BigFppfOver.toScheme B S hS).map (t.value ≫ r) x =
      (BigFppfOver.toScheme B S hS).map r ((BigFppfOver.toScheme B S hS).map t.value x) := by
    rw [Functor.map_comp]
    exact Scheme.Hom.comp_apply _ _ _
  exact iff_of_eq (congrArg _ hx.symm)

/-- The base change of a Gorenstein morphism of algebraic spaces that is locally of finite
presentation is Gorenstein. -/
theorem isGorenstein_of_isPullback {X Y Y' : AlgebraicSpaces B S hS}
    {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : W ⟶ X.1} {q : W ⟶ Y'.1} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (sq : IsPullback p q f.hom g.hom) (hf : IsLocallyOfFinitePresentation B S hS f.hom)
    (hg : IsGorenstein B S hS f.hom) : IsGorenstein B S hS q := fun w ↦
  (isGorensteinAt_iff_of_isPullback B S hS f g sq (isFlat_of_isGorenstein B S hS _ hg) hf w).mpr
    (hg _)

end Space

end AlgebraicGeometry
